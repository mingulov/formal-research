import FormalResearch.Quantum.ClassicalComparison

/-!
# Sharp binary inequality for arbitrary positive semidefinite branches

Full-rank marginals are eliminated by adding a vanishing amount of
maximally mixed noise. No support projection or normalization is left
as an assumption beyond positive branches and unit total mass.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Set Real Filter
open scoped MatrixOrder ComplexOrder Kronecker Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D : Sq ι} {N E : Sq κ}

theorem UniformAvg.attenuation_bound (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) :
    h t * deficit M D ≤ log 2 * deficit M (t • D) := by
  have one := m.representation p hm hp hn (t:=1) ⟨by norm_num,le_rfl⟩
  simp only [one_smul,one_mul] at one
  rw [one,m.representation p hm hp hn ht,(m.law p).mul,(m.law p).mul]
  exact (m.law p).mono (continuous_const.mul h_cont).continuousOn
    (continuous_const.mul (h_cont.comp (continuous_const.mul continuous_id'))).continuousOn
    (fun _ hx => (h_product ht hx).1)

theorem UniformAvg.support_bound (m : UniformAvg)
    (hm : M.PosDef) (tm : M.trace = 1) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosDef) (tn : N.trace = 1) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef) :
    deficit M D * deficit N E ≤ log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  let p : Laws M D := fun _ hu => Classical.choice (point_law hu hm tm hp hn)
  let q : Laws N E := fun _ hu => Classical.choice (point_law hu ha tn hb hc)
  have one := m.representation p hm hp hn (t:=1) ⟨by norm_num,le_rfl⟩
  simp only [one_smul,one_mul] at one
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (m.classicalization p hm tm hp hn
    ha.posSemidef hb hc) (Real.log_pos (by norm_num)).le)
  rw [one,mul_comm ((m.law p).L _),(m.law p).mul,(m.law p).mul]
  apply (m.law p).mono (continuous_const.mul h_cont).continuousOn
    (continuousOn_const.mul (attenuation_cont ha hb hc))
  intro x hx
  change deficit N E * h x ≤ log 2 * deficit N (x • E)
  rw [mul_comm (deficit N E)]
  exact m.attenuation_bound q ha hb hc hx

def white (ι : Type) [Fintype ι] [DecidableEq ι] : Sq ι :=
  (Fintype.card ι : ℝ)⁻¹ • (1:Sq ι)

def smooth (M : Sq ι) (t : ℝ) := (1-t) • M + t • white ι

def damp (D : Sq ι) (t : ℝ) := (1-t) • D

theorem white_pos [Nonempty ι] : (white ι).PosDef :=
  (PosDef.one : (1:Sq ι).PosDef).smul (by positivity : 0 < (Fintype.card ι : ℝ)⁻¹)

theorem trace_smooth [Nonempty ι] (tm : M.trace = 1) (t : ℝ) : (smooth M t).trace = 1 := by
  have w : (white ι).trace = 1 := by
    rw [white,trace_smul,trace_one,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  rw [smooth,trace_add,trace_smul,trace_smul,tm,w,← add_smul,sub_add_cancel,one_smul]

theorem smooth_pos [Nonempty ι] (hm : M.PosSemidef) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (smooth M t).PosDef := by
  rw [smooth,add_comm]
  exact (white_pos.smul ht.1).add_posSemidef (hm.smul (sub_nonneg.mpr ht.2))

theorem smooth_nonneg [Nonempty ι] (hm : M.PosSemidef) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (smooth M t).PosSemidef :=
  (hm.smul (sub_nonneg.mpr ht.2)).add (white_pos.posSemidef.smul ht.1)

theorem smooth_plus [Nonempty ι] (hp : (M+D).PosSemidef) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (smooth M t+damp D t).PosSemidef := by
  rw [show smooth M t+damp D t = smooth (M+D) t by
    unfold damp smooth; rw [smul_add]; abel]
  exact smooth_nonneg hp ht

theorem smooth_minus [Nonempty ι] (hn : (M-D).PosSemidef) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (smooth M t-damp D t).PosSemidef := by
  rw [show smooth M t-damp D t = smooth (M-D) t by
    unfold damp smooth; rw [smul_sub]; abel]
  exact smooth_nonneg hn ht

theorem smooth_cont (M : Sq ι) : Continuous (smooth M) :=
  ((continuous_const.sub continuous_id').smul continuous_const).add
    (continuous_id'.smul continuous_const)

omit [Fintype ι] [DecidableEq ι] in
theorem damp_cont (D : Sq ι) : Continuous (damp D) :=
  (continuous_const.sub continuous_id').smul continuous_const

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem tensor_cont {A : ℝ → Sq ι} {B : ℝ → Sq κ}
    (a : Continuous A) (b : Continuous B) : Continuous (fun t => A t ⊗ₖ B t) :=
  continuous_matrix fun i j => (a.matrix_elem i.1 j.1).mul (b.matrix_elem i.2 j.2)

omit [DecidableEq ι] in
theorem nonempty_of_trace (tm : M.trace = 1) : Nonempty ι := by
  by_contra e
  have : IsEmpty ι := not_nonempty_iff.mp e
  simp [Matrix.trace] at tm

/-- Sharp upper erasure bound in deficit notation. Both marginal
matrices and all four branch states may be singular. -/
theorem erasure_deficit
    (hm : M.PosSemidef) (tm : M.trace = 1) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (tn : N.trace = 1) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef) :
    deficit M D * deficit N E ≤ log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) := by
  obtain ⟨m⟩ := uniform_exists
  have := nonempty_of_trace tm
  have := nonempty_of_trace tn
  let F (t : ℝ) := deficit (smooth M t) (damp D t) * deficit (smooth N t) (damp E t)
  let G (t : ℝ) := log 2 * deficit (smooth M t ⊗ₖ smooth N t) (damp D t ⊗ₖ damp E t)
  have hF : ContinuousOn F (Icc 0 1) :=
    (deficit_cont (smooth_cont M) (damp_cont D) (fun _ h => smooth_nonneg hm h)
      (fun _ h => smooth_plus hp h) (fun _ h => smooth_minus hn h)).mul
    (deficit_cont (smooth_cont N) (damp_cont E) (fun _ h => smooth_nonneg ha h)
      (fun _ h => smooth_plus hb h) (fun _ h => smooth_minus hc h))
  have hG : ContinuousOn G (Icc 0 1) :=
    continuousOn_const.mul
      (deficit_cont (tensor_cont (smooth_cont M) (smooth_cont N))
        (tensor_cont (damp_cont D) (damp_cont E))
        (fun _ h => (smooth_nonneg hm h).kronecker (smooth_nonneg ha h))
        (fun _ h => joint_psd (smooth_plus hp h) (smooth_minus hn h)
          (smooth_plus hb h) (smooth_minus hc h))
        (fun _ h => joint_minus (smooth_plus hp h) (smooth_minus hn h)
          (smooth_plus hb h) (smooth_minus hc h)))
  have lim (f : ℝ → ℝ) (h : ContinuousOn f (Icc 0 1)) :
      Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    exact (h 0 ⟨le_rfl,zero_le_one⟩).mono Ioc_subset_Icc_self
  have e : F 0 ≤ G 0 := by
    apply le_of_tendsto_of_tendsto (lim F hF) (lim G hG)
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    have h := Ioc_subset_Icc_self ht
    exact m.support_bound (smooth_pos hm ht) (trace_smooth tm t)
      (smooth_plus hp h) (smooth_minus hn h) (smooth_pos ha ht)
      (trace_smooth tn t) (smooth_plus hb h) (smooth_minus hc h)
  simpa only [F,G,smooth,damp,sub_zero,one_smul,zero_smul,add_zero] using e

end FormalResearch.Quantum.Erasure
