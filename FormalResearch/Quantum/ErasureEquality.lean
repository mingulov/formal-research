import FormalResearch.Quantum.SupportCompletion

/-!
# Sharpness and full equality classification

First undo normalization using homogeneity. Then fill the kernels of
both marginals by perfectly erased mass. Unlike a perturbation, this
preserves equality exactly. The final statement uses only the four
original subnormalized PSD branches.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M D P Q : Sq ι} {N E R S : Sq κ}

theorem deficit_scale (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    {c : ℝ} (hc : 0 < c) : deficit (c • M) (c • D) = c * deficit M D := by
  rw [deficit,← smul_add,← smul_sub,trace_scale hp hc,trace_scale hn hc,
    trace_scale hm hc,trace_add,trace_sub,Complex.add_re,Complex.sub_re,deficit]
  ring

omit [DecidableEq ι] in
theorem trace_normalizer [Nonempty ι] (hm : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (c • M).trace = 1 := by
  have h := Complex.pos_iff.mp hm.trace_pos
  refine ⟨M.trace.re⁻¹,inv_pos.mpr h.1,?_⟩
  have e : M.trace = (M.trace.re : ℂ) := Complex.ext rfl h.2.symm
  rw [trace_smul,Complex.real_smul,Complex.ofReal_inv]
  conv_lhs => rhs; rw [e]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.1.ne')

omit [DecidableEq ι] in
theorem QuantumErasure.unscale {c : ℝ} (hc : 0 < c)
    (s : QuantumErasure (c • M) (c • D)) : QuantumErasure M D := by
  obtain ⟨T,ht,t3,e⟩ := s
  rw [Matrix.smul_mul] at e
  have v := congrArg (fun A => c⁻¹ • A) e
  rw [inv_smul_smul₀ hc.ne',inv_smul_smul₀ hc.ne'] at v
  exact ⟨T,ht,t3,v⟩

theorem unnormalized_rigidity [Nonempty ι] [Nonempty κ]
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosDef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (eq : deficit M D * deficit N E = log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E)) :
    QuantumErasure M D ∨ QuantumErasure N E := by
  obtain ⟨a,ma,ta⟩ := trace_normalizer hm
  obtain ⟨b,mb,tb⟩ := trace_normalizer ha
  have joint : deficit (a • M) (a • D) * deficit (b • N) (b • E) =
      log 2 * deficit ((a • M) ⊗ₖ (b • N)) ((a • D) ⊗ₖ (b • E)) := by
    rw [deficit_scale hm.posSemidef hp hn ma,deficit_scale ha.posSemidef hb hc mb,
      smul_kronecker,kronecker_smul,smul_smul,smul_kronecker,kronecker_smul,smul_smul,
      deficit_scale (hm.posSemidef.kronecker ha.posSemidef)
        (joint_psd hp hn hb hc) (joint_minus hp hn hb hc) (mul_pos ma mb)]
    linarith only [congrArg (fun v => (a*b)*v) eq]
  have e := support_rigidity (hm.smul ma) ta
    (by rw [← smul_add]; exact hp.smul ma.le)
    (by rw [← smul_sub]; exact hn.smul ma.le)
    (ha.smul mb) tb
    (by rw [← smul_add]; exact hb.smul mb.le)
    (by rw [← smul_sub]; exact hc.smul mb.le) joint
  exact e.imp (QuantumErasure.unscale ma) (QuantumErasure.unscale mb)

theorem rigidity [Nonempty ι] [Nonempty κ]
    (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef)
    (eq : deficit M D * deficit N E = log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E)) :
    QuantumErasure M D ∨ QuantumErasure N E := by
  obtain ⟨K,hk,mk,pk⟩ := kernel_fill hm
  obtain ⟨L,hl,nl,pl⟩ := kernel_fill ha
  have e : deficit (M+K) D * deficit (N+L) E =
      log 2 * deficit ((M+K) ⊗ₖ (N+L)) (D ⊗ₖ E) := by
    rw [deficit_fill hm hp hn hk mk,deficit_fill ha hb hc hl nl,
      pair_fill hm hp hn hk mk ha hb hc hl nl]
    exact eq
  have r := unnormalized_rigidity pk
    (by rw [show M+K+D = M+D+K by abel]; exact hp.add hk)
    (by rw [show M+K-D = M-D+K by abel]; exact hn.add hk) pl
    (by rw [show N+L+E = N+E+L by abel]; exact hb.add hl)
    (by rw [show N+L-E = N-E+L by abel]; exact hc.add hl) e
  exact r.imp (fun t => t.restrict hm hp hn hk mk pk) (fun t => t.restrict ha hb hc hl nl pl)

theorem equality_iff [Nonempty ι] [Nonempty κ]
    (hm : M.PosSemidef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ha : N.PosSemidef) (hb : (N+E).PosSemidef) (hc : (N-E).PosSemidef) :
    deficit M D * deficit N E = log 2 * deficit (M ⊗ₖ N) (D ⊗ₖ E) ↔
      ErasureSplit M D ∨ ErasureSplit N E := by
  refine ⟨fun eq => ?_,equality_of_erasure hm hp hn ha hb hc⟩
  exact (rigidity hm hp hn ha hb hc eq).imp
    (fun s => s.split hm (contrast_hermitian hm.isHermitian hp.isHermitian))
    (fun s => s.split ha (contrast_hermitian ha.isHermitian hb.isHermitian))

/-- The upper bound is attained exactly when *at least one* factor
splits into two orthogonal revealing states and a common fair state. -/
theorem binary_xor_equality
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (tm : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tn : (R+S).trace = 1) :
    conditionalEntropy (cq (xorZero P Q R S) (xorOne P Q R S)) =
      log 2 - (log 2 - conditionalEntropy (cq P Q)) * (log 2 - conditionalEntropy (cq R S)) / log 2
      ↔ ErasureExperiment P Q ∨ ErasureExperiment R S := by
  have z : (xorZero P Q R S).PosSemidef := (hp.kronecker hr).add (hq.kronecker hs)
  have o : (xorOne P Q R S).PosSemidef := (hp.kronecker hs).add (hq.kronecker hr)
  have tr : (xorZero P Q R S + xorOne P Q R S).trace = 1 := by
    rw [xor_marginal,trace_kronecker,tm,tn,one_mul]
  have := nonempty_of_trace tm
  have := nonempty_of_trace tn
  have e := equality_iff (hp.add hq) (branches hp hq).1 (branches hp hq).2
    (hr.add hs) (branches hr hs).1 (branches hr hs).2
  rw [conditional_deficit hp hq tm,conditional_deficit hr hs tn,← xor_marginal,
    ← xor_contrast,conditional_deficit z o tr,← erasure_experiment_iff,
    ← erasure_experiment_iff] at e
  rw [conditional_eq z o,conditional_eq hp hq,conditional_eq hr hs,eq_sub_iff_add_eq,
    add_comm,← eq_sub_iff_add_eq,
    div_eq_iff (Real.log_pos (by norm_num)).ne',mul_comm (_ - _) (log 2)]
  exact e

end FormalResearch.Quantum.Erasure
