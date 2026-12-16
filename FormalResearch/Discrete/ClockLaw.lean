import FormalResearch.Discrete.TightProduct

/-!
# Finite events for the clock construction

All the probability spaces below are finite. The table restriction
step requires injectivity: reusing one trigger for two selected
triples would not give the asserted product law.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {X Y ι κ : Type} [Fintype X] [Fintype Y] [Fintype ι] [Fintype κ]

theorem Law.av_le (p : Law X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    p.av f ≤ p.av g := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (p.nn x)

theorem Law.av_bound (p : Law X) {f : X → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) :
    p.av f ≤ a := (p.av_le h).trans_eq (p.av_const a)

theorem Law.av_scale (p : Law X) (c : ℝ) (f : X → ℝ) :
    p.av (fun x => c*f x) = c*p.av f := by
  rw [av,av,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Law.av_comm (p : Law X) (q : Law Y) (f : X → Y → ℝ) :
    p.av (fun x => q.av (f x)) = q.av (fun y => p.av (fun x => f x y)) := by
  simp only [av,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Law.mass_le (p : Law X) {A B : X → Prop} (h : ∀ x, A x → B x) :
    p.mass A ≤ p.mass B := by
  apply p.av_le
  intro x
  by_cases a : A x
  · simp [a,h x a]
  by_cases b : B x <;> simp [a,b]

theorem Law.mass_nonneg (p : Law X) (A : X → Prop) : 0 ≤ p.mass A := by
  unfold mass av
  exact sum_nonneg fun x _ => mul_nonneg (p.nn x) (by by_cases h : A x <;> simp [h])

theorem Law.mass_one (p : Law X) (A : X → Prop) : p.mass A ≤ 1 :=
  p.av_bound (fun _ => by split <;> simp)

theorem Law.mass_empty (p : Law X) {A : X → Prop} (h : ∀ x, ¬ A x) : p.mass A = 0 := by
  simp [mass,h,p.av_const]

theorem Law.mass_single (p : Law X) (x : X) : p.mass (fun y => y = x) = p.p x := by
  simp [mass,av,mul_ite]

def Law.independent (p : Law X) (q : Law Y) : Law (X × Y) where
  p z := p.p z.1 * q.p z.2
  nn _ := mul_nonneg (p.nn _) (q.nn _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum,p.total,q.total]

theorem Law.independent_av (p : Law X) (q : Law Y) (f : X × Y → ℝ) :
    (p.independent q).av f = p.av (fun x => q.av (fun y => f (x,y))) := by
  simp only [av,independent,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem Law.independent_mass (p : Law X) (q : Law Y) (A : X × Y → Prop) :
    (p.independent q).mass A = p.av (fun x => q.mass (fun y => A (x,y))) := by
  rw [mass,independent_av]
  rfl

theorem independent_uniform [Nonempty X] [Nonempty Y] :
    (uniform X).independent (uniform Y) = uniform (X × Y) := by
  apply Law.ext_p
  intro x
  simp [uniform,Law.independent,mul_comm]

theorem uniform_equiv [Nonempty X] [Nonempty Y] (e : X ≃ Y) :
    (uniform X).map e = uniform Y := by
  apply Law.ext_p
  intro y
  simp [uniform,Law.map,← e.eq_symm_apply,Fintype.card_congr e]

theorem uniform_add [AddCommGroup X] [AddCommGroup Y] (f : X → Y)
    (add : ∀ x y, f (x+y) = f x + f y) (onto : Function.Surjective f) :
    (uniform X).map f = uniform Y := by
  let p := (uniform X).map f
  have inv (y z : Y) : p.p y = p.p z := by
    obtain ⟨a,ha⟩ := onto (z-y)
    have e := Equiv.sum_comp (Equiv.addRight a) (fun x => if f x = z then (uniform X).p x else 0)
    refine Eq.trans ?_ e
    apply sum_congr rfl
    intro x _
    have h : f (x+a) = z ↔ f x = y := by
      rw [add,ha,← add_sub_assoc,sub_eq_iff_eq_add,add_comm (f x),add_right_inj]
    simp [h,uniform]
  apply Law.ext_p
  intro y
  have t : (Fintype.card Y : ℝ) * p.p y = 1 := by
    rw [← p.total]
    conv_rhs => arg 2; ext z; rw [inv z y]
    simp
  change p.p y = (Fintype.card Y:ℝ)⁻¹
  rw [← one_div,eq_div_iff (by positivity),mul_comm]
  exact t

variable [DecidableEq ι] [DecidableEq κ]

theorem block_av (p : ι → Law X) (f : ι → X → ℝ) :
    (block p).av (fun x => ∏ i, f i (x i)) = ∏ i, (p i).av (f i) := by
  simp only [Law.av,block,Fintype.prod_sum,prod_mul_distrib]

theorem block_mass (p : ι → Law X) (A : ι → X → Prop) :
    (block p).mass (fun x => ∀ i, A i (x i)) = ∏ i, (p i).mass (A i) := by
  unfold Law.mass
  rw [← block_av]
  simp only [Fintype.prod_ite_zero,prod_const_one]
  apply Law.av_congr
  intro x _
  by_cases h : ∀ i, A i (x i) <;> simp only [h,↓reduceIte]

omit [Fintype X] [DecidableEq ι] in
theorem prod_extend (g : ι → κ) (hg : Function.Injective g) (f : ι → X → ℝ)
    (x : κ → X) :
    ∏ k, Function.extend g f (fun _ _ => 1) k (x k) = ∏ i, f i (x (g i)) := by
  rw [← prod_subset (subset_univ (univ.image g)) (by
    intro k _ h
    rw [Function.extend_apply' _ _ _ (by simpa using h)])]
  rw [prod_image hg.injOn]
  simp only [hg.extend_apply]

theorem block_restrict (p : Law X) (g : ι → κ) (hg : Function.Injective g) :
    (block (fun _ : κ => p)).map (fun x i => x (g i)) = block (fun _ : ι => p) := by
  apply Law.ext_p
  intro y
  let f (i : ι) (x : X) : ℝ := if x = y i then 1 else 0
  let h := Function.extend g f (fun _ _ => 1)
  have e : (block (fun _ : κ => p)).av (fun x => ∏ k, h k (x k)) =
      (block (fun _ : ι => p)).p y := by
    rw [block_av,← prod_subset (subset_univ (univ.image g)) (by
      intro k _ hk
      unfold h
      rw [Function.extend_apply' _ _ _ (by simpa using hk),Law.av_const])]
    rw [prod_image hg.injOn]
    simp only [h,hg.extend_apply]
    apply prod_congr rfl
    intro i _
    exact p.mass_single _
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [show (∏ k, h k (x k)) = _ from prod_extend g hg f x]
  simp only [f,Fintype.prod_ite_zero,prod_const_one,funext_iff,mul_ite,mul_one,mul_zero]

end FormalResearch.Discrete.Tight
