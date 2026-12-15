import FormalResearch.Discrete.StarSheet

/-!
# One ordered edge: all role orders contribute

Conditional on distinct IDs there are r! disjoint possible charts,
each carrying the same free phase cost.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


theorem partition_mass {A X : Type} [Fintype A] [Fintype X] (p : Law X)
    (Q : X → Prop) (P : A → X → Prop) (e : ∀ x, Q x ↔ ∃ a, P a x)
    (uniq : ∀ x a b, P a x → P b x → a = b) :
    p.mass Q = ∑ a, p.mass (P a) := by
  unfold Law.mass Law.av
  rw [sum_comm (f:=fun a x => p.p x * if P a x then 1 else 0)]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : Q x
  · obtain ⟨a,u⟩ := (e x).mp h
    rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [h,u]
    exact fun b _ g => by rw [if_neg (fun v => g (uniq x b a v u)),mul_zero]
  have no (a) : ¬ P a x := fun v => h ((e x).mpr ⟨a,v⟩)
  simp [h,no]

theorem fixed_phases (hr : 0 < r) (y : Fin q → Duo) :
    (uniform (Fin r → Fin q → Duo)).mass (fun v => ∀ t, ∑ i, v i t = y t) =
      ((9:ℝ)^q)⁻¹ := by
  let f (v : Fin r → Fin q → Duo) : Fin q → Duo := fun t => ∑ i, v i t
  have add : ∀ x y, f (x+y) = f x + f y := by
    intro x z
    funext t
    simp [f,sum_add_distrib]
  have onto : Function.Surjective f := fun y => ⟨fun i => if i = ⟨0,hr⟩ then y else 0,by
    funext t; simp [f,ite_apply]⟩
  have h := (uniform (Fin r → Fin q → Duo)).mass_map f (fun w => w = y)
  rw [uniform_add f add onto,Law.mass_single] at h
  rw [show (fun v : Fin r → Fin q → Duo => ∀ t, ∑ i, v i t = y t) =
    (fun v => f v = y) from funext fun _ => propext funext_iff.symm,← h]
  have d : Fintype.card Duo = 9 := by rw [Fintype.card_prod,ZMod.card]
  simp [uniform,d]

variable {W : Type} [Readout W k J] [Fintype J]

def paint (x : Fin r → J) (v : Fin r → Fin q → Duo) (i : Fin r) : Token q J := (x i,v i)

theorem one_placement (T : Fin q → W) {x : Fin r → J} (h : Function.Injective x)
    (loc : Role k ≃ Fin r) :
    (uniform (Atlas k J × (Fin r → Fin q → Duo))).mass
      (fun z => Realizes z.1 T (paint x z.2 ∘ loc)) =
      ((k+3).factorial:ℝ)⁻¹ ^ (k+3) * ((9:ℝ)^q)⁻¹ := by
  rw [← independent_uniform,Law.independent_mass,← mapped_rate (h.comp loc.injective),
    mul_comm,Law.mass,← Law.av_scale]
  apply Law.av_congr
  intro σ _
  let Y : Fin q → Duo := fun t => Readout.read (T t) (x ∘ loc)
  by_cases good : Mapped σ (x ∘ loc)
  · rw [if_pos good,mul_one,← fixed_phases (r:=r) (by have := role_size loc; omega) Y]
    unfold Law.mass
    apply Law.av_congr
    intro v _
    have eq : Realizes σ T (paint x v ∘ loc) ↔ ∀ t, ∑ i, v i t = Y t := by
      change Mapped σ (x ∘ loc) ∧ (∀ t, ∑ a, v (loc a) t = Y t) ↔ _
      rw [and_iff_right good]
      exact forall_congr' fun t => by rw [loc.sum_comp (fun i => v i t)]
    by_cases b : ∀ t, ∑ i, v i t = Y t <;> simp only [eq,b,↓reduceIte]
  rw [if_neg good,mul_zero]
  exact Law.mass_empty _ fun v hv => good hv.1

def tax (r : ℕ) := ((r.factorial:ℝ)⁻¹)^(r-1)

theorem tax_pos (r : ℕ) : 0 < tax r := by
  have := Nat.factorial_pos r
  unfold tax
  positivity

theorem charted_order (hr : r = k+3) (T : Fin q → W) {x : Fin r → J}
    (h : Function.Injective x) :
    (uniform (Atlas k J × (Fin r → Fin q → Duo))).mass
      (fun z => paint x z.2 ∈ ordered r (sheet z.1 T)) = tax r / 9^q := by
  let P (loc : Role k ≃ Fin r) (z : Atlas k J × (Fin r → Fin q → Duo)) :=
    Realizes z.1 T (paint x z.2 ∘ loc)
  rw [partition_mass _ _ P (fun z => sheet_iff hr _) (fun z a b ha hb =>
    mapped_unique (x:=x) ha.1 hb.1)]
  unfold P
  simp_rw [one_placement T h,sum_const,card_univ,loc_card hr,nsmul_eq_mul,← hr]
  have pos : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have g : ((r.factorial:ℝ)⁻¹)^r =
      (r.factorial:ℝ)⁻¹ * ((r.factorial:ℝ)⁻¹)^(r-1) := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [tax,g]
  field_simp

end FormalResearch.Discrete.Tight.Star
