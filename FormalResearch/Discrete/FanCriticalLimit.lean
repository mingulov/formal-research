import FormalResearch.Discrete.FanValueRegular

/-!
# The limiting price at each fixed width

This limit uses only the one-parameter scalar profile; the
original relation, the number of columns and their degrees are gone.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem iid_lowest {z : ℝ} (m : z ∈ iidValues s L) : iidValue s L ≤ z := by
  obtain ⟨V,inst,w,f,n,e,rfl⟩ := m
  exact iid_test n e

theorem iid_nested (hs : 1 ≤ s) (x₀ : 0 ≤ x) (h : x ≤ y) :
    iidValue s y ≤ iidValue s x ∧ iidValue s x - (y-x) ≤ iidValue s y := by
  have y₀ := x₀.trans h
  constructor
  · rcases x₀.eq_or_lt with g|g
    · have u := iid_positive hs x₀
      rw [← g,add_zero,div_one] at u
      rw [← g]
      exact (iid_le_one hs y₀).trans u
    apply le_csInf (show (iidValues s x).Nonempty from ⟨_,iid_const hs x₀⟩)
    rintro z ⟨V,inst,w,f,n,e,rfl⟩
    have q := g.trans_le h
    let j (i : V) := y/x*f i
    have a : ∀ i, 0 ≤ j i := fun i => mul_nonneg (by positivity) (n i)
    have b : s*w.av j = y := by
      unfold j
      rw [Law.av_scale,mul_left_comm,e,div_mul_cancel₀ _ g.ne']
    have r := (trial_scale a b y₀ (a:=x/y) (by positivity) ((div_le_one q).mpr h)).2.1
    have k : (fun i => x/y*j i) = f := by funext i; unfold j; field_simp
    rw [k,div_mul_cancel₀ _ q.ne'] at r
    exact (iid_test a b).trans r
  rcases y₀.eq_or_lt with g|g
  · rw [← le_antisymm h (by linarith),sub_self,sub_zero]
  apply le_csInf (show (iidValues s y).Nonempty from ⟨_,iid_const hs y₀⟩)
  rintro z ⟨V,inst,w,f,n,e,rfl⟩
  have a := trial_scale n e y₀ (a:=x/y) (by positivity) ((div_le_one g).mpr h)
  have z := (iid_lowest a.1).trans a.2.2
  rw [div_mul_cancel₀ _ g.ne',sub_mul,one_mul,div_mul_cancel₀ _ g.ne'] at z
  linarith only [z]

theorem iid_stable (hs : 1 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |iidValue s x - iidValue s y| ≤ |x-y| := by
  rw [abs_le]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have b := iid_nested hs hx h
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have b := iid_nested hs hy h
    constructor <;> linarith

theorem critical_limit (hs : 1 ≤ s) (P : ℕ → ℝ)
    (hp : ∀ᶠ d in atTop, 0 < P d ∧ P d < 1)
    (h : 0 ≤ L)
    (lim : Tendsto (fun d : ℕ => (s:ℝ)*d*(1-P d)) atTop (𝓝 L)) :
    Tendsto (fun d => priceAt s d (P d)) atTop (𝓝 (iidValue s L)⁻¹) := by
  let ℓ (d : ℕ) := totalLoss s d (P d)
  have l : Tendsto ℓ atTop (𝓝 L) := by
    simpa only [mul_assoc,ℓ,totalLoss,scaleLoss] using lim
  have v : Tendsto (fun d => iidError d (ℓ d)) atTop (𝓝 0) :=
    (l.mul (l.add_const 2)).div_atTop tendsto_natCast_atTop_atTop
  have m : Tendsto (fun d => (priceAt s d (P d))⁻¹) atTop (𝓝 (iidValue s L)) := by
    have b := v.add (l.sub_const L).abs
    rw [sub_self,abs_zero,add_zero] at b
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hp,eventually_ge_atTop 2,b.eventually_lt_const he] with d p n r
    have e := critical_window hs n p.1 p.2
    rw [mul_assoc (s:ℝ)] at e
    rw [Real.dist_eq]
    refine lt_of_le_of_lt ?_ r
    exact (abs_sub_le _ (iidValue s (ℓ d)) _).trans
      (add_le_add e (iid_stable hs (total_nn _ _ p.2.le) h))
  have a : 0 < iidValue s L := lt_of_lt_of_le (by positivity) (iid_positive hs h)
  simpa only [inv_inv] using m.inv₀ a.ne'

end FormalResearch.Discrete.Paths.Fan
