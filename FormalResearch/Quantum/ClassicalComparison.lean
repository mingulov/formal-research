import FormalResearch.Quantum.ShiftedDerivatives
import FormalResearch.Quantum.ConvexTail

/-!
# Entropy-level one-sided classicalization in finite dimension

The convexity parameter is the additive shift s. It is not the sign
attenuation x. The unperturbed terms cancel exactly, before taking any
limit. The entropy conclusion is valid at s = 0 by continuity.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Set Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D : Sq ι} {N E : Sq κ} {s : ℝ}

theorem Avg.centered {a : ℝ} (v : Avg a) (f g : ℝ → ℝ) (c : ℝ) :
    v.L (fun x => (f x + g x)/2 - c) = (v.L f + v.L g)/2 - c := by
  have eq : (fun x => (f x + g x)/2 - c) =
      (2:ℝ)⁻¹ • (f+g) - fun _ => c := by
    funext x
    simp only [Pi.sub_apply,Pi.smul_apply,Pi.add_apply,smul_eq_mul,div_eq_inv_mul]
  rw [eq,map_sub,map_smul,map_add,v.const,smul_eq_mul,div_eq_inv_mul]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem kronecker_neg (X : Sq ι) (Y : Sq κ) : X ⊗ₖ (-Y) = -(X ⊗ₖ Y) := by
  ext i j
  simp [kroneckerMap_apply]

theorem UniformAvg.plus_shift (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (hs : 0 < s) :
    (m.law p).L (fun x => m.metric ((N+x • E)+s • (1:Sq κ)) 1) ≤
      m.metric (M ⊗ₖ N + D ⊗ₖ E + s • (M ⊗ₖ (1:Sq κ))) (M ⊗ₖ (1:Sq κ)) := by
  have id : (1:Sq κ).PosDef := PosDef.one
  have h := m.shift_comparison p hm hp hn (shift_pos ha id hs)
    (shift_left hb id hs) (shift_right hc id hs)
  have e : joint M D (N+s • (1:Sq κ)) E =
      M ⊗ₖ N + D ⊗ₖ E + s • (M ⊗ₖ (1:Sq κ)) := by
    unfold joint
    rw [kronecker_add,kronecker_smul]
    abel
  rw [e] at h
  refine le_trans (le_of_eq ?_) h
  apply (m.law p).congr
  intro x hx
  rw [m.metric_identity (shift_pos (tilt_semidef hb hc hx) id hs),shift_plus N (x • E)]

theorem UniformAvg.shifted_comparison (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (tr : M.trace = 1) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (hs : 0 < s) :
    (m.law p).L (fun x => m.shiftedCurv N (x • E) 1 s) ≤
      m.shiftedCurv (M ⊗ₖ N) (D ⊗ₖ E) (M ⊗ₖ (1:Sq κ)) s := by
  have a := m.plus_shift p hm hp hn ha hb hc hs
  have b := m.plus_shift p hm hp hn ha (E:=-E) (by rwa [← sub_eq_add_neg])
    (by rwa [sub_neg_eq_add]) hs
  simp only [smul_neg,kronecker_neg,← sub_eq_add_neg] at b
  have c : m.metric (M ⊗ₖ N + s • (M ⊗ₖ (1:Sq κ))) (M ⊗ₖ (1:Sq κ)) =
      m.metric (N+s • (1:Sq κ)) 1 := by
    rw [← kronecker_smul,← kronecker_add,m.metric_unperturbed hm tr (shift_pos ha PosDef.one hs),
      m.metric_identity (shift_pos ha PosDef.one hs)]
  unfold shiftedCurv
  rw [(m.law p).centered
    (fun x => m.metric ((N+x • E)+s • (1:Sq κ)) 1)
    (fun x => m.metric ((N-x • E)+s • (1:Sq κ)) 1) _,c]
  exact sub_le_sub_right (div_le_div_of_nonneg_right (add_le_add a b) (by norm_num)) _

omit [DecidableEq ι] [DecidableEq κ] in
theorem joint_minus (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef) :
    (M ⊗ₖ N - D ⊗ₖ E).PosSemidef := by
  have h := joint_psd hp hn (B:=-E) (A:=N) (by rwa [← sub_eq_add_neg])
    (by rwa [sub_neg_eq_add])
  simpa only [joint,kronecker_neg,← sub_eq_add_neg] using h

/-- Equation (4) at the entropy level. The second system need not be
normalized and its marginal may be singular. -/
theorem UniformAvg.classicalization (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (tr : M.trace = 1) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef) :
    (m.law p).L (fun x => deficit N (x • E)) ≤ deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  let v := m.law p
  let Z := M ⊗ₖ (1:Sq κ)
  let A := M ⊗ₖ N
  let B := D ⊗ₖ E
  let I := (1:Sq κ)
  have id : I.PosDef := PosDef.one
  have hz : Z.PosDef := hm.kronecker id
  have pa : A.PosSemidef := hm.posSemidef.kronecker ha
  have pp : (A+B).PosSemidef := joint_psd hp hn hb hc
  have pn : (A-B).PosSemidef := joint_minus hp hn hb hc
  let f (t : ℝ) := shifted A B Z t - v.L (fun x => shifted N (x • E) I t)
  let g (t : ℝ) := shiftedSlope A B Z t - v.L (fun x => shiftedSlope N (x • E) I t)
  let k (t : ℝ) := m.shiftedCurv A B Z t - v.L (fun x => m.shiftedCurv N (x • E) I t)
  have cont (t : ℝ) (_ : 0 < t) : ContinuousOn f (Icc 0 t) :=
    (shifted_cont pa pp pn hz t).sub (v.shifted_cont ha hb hc id t)
  have fg (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t :=
    (m.shifted_derivs pa pp pn hz ht).1.sub (v.shifted_derivs m ha hb hc id ht).1
  have gk (t : ℝ) (ht : 0 < t) : HasDerivAt g (k t) t :=
    (m.shifted_derivs pa pp pn hz ht).2.sub (v.shifted_derivs m ha hb hc id ht).2
  have nn (t : ℝ) (ht : 0 < t) : 0 ≤ k t :=
    sub_nonneg.mpr (m.shifted_comparison p hm tr hp hn ha hb hc ht)
  let C := (Eᴴ*E).trace.re
  have tails (t : ℝ) (ht : 0 < t) : t*f t ≤ m.metric Z B ∧ -C ≤ t*f t := by
    have a := m.shift_bound pa pp pn hz ht
    let j (x : ℝ) := t * shifted N (x • E) I t
    have b (x) (hx : x ∈ Icc (-1:ℝ) 1) : 0 ≤ j x ∧ j x ≤ C := by
      have u := m.shift_bound ha (tilt_semidef hb hc hx) (tilt_minus hb hc hx) id ht
      exact ⟨mul_nonneg ht.le u.1,u.2.trans (unit_metric_bound m E hx)⟩
    have up := v.upper j 0 C b
    have low := v.lower j 0 C b
    have e : t*f t = t*deficit (A+t • Z) B - v.L j := by
      unfold f
      rw [mul_sub,v.mul]
      rfl
    rw [e]
    constructor <;> linarith only [up,low,a.2,mul_nonneg ht.le a.1]
  have result := convex_tail f g k (m.metric Z B) C cont fg gk nn
    (fun t ht => (tails t ht).1) (fun t ht => (tails t ht).2)
  simpa only [f,shifted,zero_smul,add_zero,sub_nonneg] using result

end FormalResearch.Quantum.Erasure
