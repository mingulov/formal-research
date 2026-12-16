import FormalResearch.Discrete.PackedStripEnergy

/-!
# How many points can a full-span packet miss?
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

theorem strip_support_cs {V A : Type} [Fintype V] [Fintype A] [DecidableEq A] (g : V → A) :
    (Fintype.card V)^2 ≤ (univ.image g).card*(∑ b, stripMass g b^2) := by
  have c := sum_mul_sq_le_sq_mul_sq (univ.image g) (fun _ => (1:ℕ)) (stripMass g)
  have d (b : A) (e : b∉univ.image g) : stripMass g b=0 := by
    rw [strip_mass,card_eq_zero]
    exact eq_empty_of_forall_notMem fun y hy => e (mem_image.mpr ⟨y,mem_univ _,(mem_filter.mp hy).2⟩)
  have h : (∑ b ∈ univ.image g, stripMass g b)=∑ b, stripMass g b :=
    sum_subset (subset_univ _) fun b _ hb => d b hb
  have u : (∑ b ∈ univ.image g, stripMass g b^2)=∑ b, stripMass g b^2 :=
    sum_subset (subset_univ _) fun b _ hb => by rw [d b hb];simp
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,h,u,
    strip_all_mass] using c

variable {K ι : Type} [Field K] [CharP K 3] [Fintype K] [Fintype ι] [Algebra Trice K]
  {k s l t : ℕ} (β : K ≃ₗ[Trice] Signal k)

include β in
theorem strip_support (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    (h : StripGap x s) {f : K → Signal t} (p : ∀ j, Grade 2 (fun z => f z j))
    (w : StripIndependent (stripSamples x f)) :
    3^t*(3^s)^2+(univ.image (stripSamples x f)).card ≤
      (univ.image (stripSamples x f)).card*((3^s)^2+3^t) := by
  have e := strip_energy β v m h p w
  have b := strip_support_cs (stripSamples x f)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α:=K)) 2)
  linarith only [Nat.mul_le_mul_left (3^t*(3^s)^2) b,
    Nat.mul_le_mul_left (univ.image (stripSamples x f)).card e]

include β in
theorem strip_eight (v : Fintype.card ι=3*l) {x : ι → K} (m : Moments x)
    (h : StripGap x s) {f : K → Signal (s+1)} (p : ∀ j, Grade 2 (fun z => f z j))
    (w : StripIndependent (stripSamples x f)) :
    #{b | ¬∃ z, stripSamples x f z=b}≤8 := by
  have a := strip_support β v m h p w
  let I := univ.image (stripSamples x f)
  have e : univ.filter (fun b => ¬∃ z, stripSamples x f z=b)=Iᶜ := by ext b;simp [I]
  rw [e,card_compl,strip_card,pow_succ]
  rw [pow_succ 3 s] at a
  have r (R X : ℕ) (d : R*3*R^2+X ≤ X*(R^2+R*3)) : R*3-X≤8 := by
    by_contra! c
    have u : X+9≤R*3 := by omega
    have y : 0<R := by omega
    linarith only [d,Nat.mul_le_mul_right (R^2+R*3) u,y,show 0≤X from Nat.zero_le _]
  exact r _ _ a

end FormalResearch.Discrete.Tight.Packed
