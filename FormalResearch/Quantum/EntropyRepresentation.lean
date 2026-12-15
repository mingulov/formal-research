import FormalResearch.Quantum.AveragedLaw
import FormalResearch.Quantum.ScalarErasure

/-!
# Entropy represented by a single scalar law

For every F(M,D) with M positive definite, Tr M = 1 and M ± D positive
semidefinite, the same positive functional represents F(M,tD) for every
attenuation t ∈ [-1,1]. We compare second derivatives on the open
interval and use continuity, not invertibility, at its endpoints.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Set Real
open scoped MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M D : Sq ι} {t : ℝ}

def deficit (M D : Sq ι) : ℝ :=
  (entropyTrace (M+D) + entropyTrace (M-D))/2 - entropyTrace M

theorem deficit_neg (M D : Sq ι) : deficit M (-D) = deficit M D := by
  unfold deficit
  rw [← sub_eq_add_neg,sub_neg_eq_add,add_comm (entropyTrace (M-D))]

theorem deficit_zero (M : Sq ι) : deficit M 0 = 0 := by
  unfold deficit
  rw [add_zero,sub_zero]
  ring

theorem deficit_cont {X : Type} [TopologicalSpace X] {s : Set X}
    {A B : X → Sq ι} (ca : Continuous A) (cb : Continuous B)
    (pa : ∀ x ∈ s, (A x).PosSemidef)
    (pp : ∀ x ∈ s, (A x+B x).PosSemidef)
    (pn : ∀ x ∈ s, (A x-B x).PosSemidef) :
    ContinuousOn (fun x => deficit (A x) (B x)) s := by
  have a := entropyTrace_cont (s:=s) (ca.add cb) (fun x hx => (pp x hx).isHermitian)
  have b := entropyTrace_cont (s:=s) (ca.sub cb) (fun x hx => (pn x hx).isHermitian)
  have c := entropyTrace_cont (s:=s) ca (fun x hx => (pa x hx).isHermitian)
  exact ((a.add b).div_const 2).sub c

theorem attenuation_cont (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef) :
    ContinuousOn (fun t : ℝ => deficit M (t • D)) (Icc (-1:ℝ) 1) := by
  refine deficit_cont (A:=fun _ => M) (B:=fun t => t • D)
    continuous_const (continuous_id'.smul continuous_const)
    (fun _ _ => hm.posSemidef) (fun _ hx => tilt_semidef hp hn hx) ?_
  intro x hx
  rw [sub_eq_add_neg,← neg_smul]
  exact tilt_semidef hp hn ⟨by linarith [hx.2],by linarith [hx.1]⟩

theorem open_window {a b t : ℝ} (ht : t ∈ Ioo a b) :
    ∃ l r, t ∈ Ioo l r ∧ Icc l r ⊆ Ioo a b := by
  refine ⟨(a+t)/2,(b+t)/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
  intro x hx
  exact ⟨by linarith [hx.1,ht.1],by linarith [hx.2,ht.2]⟩

def scalarSlope (t x : ℝ) : ℝ := dh (t*x) * x
def scalarCurv (t x : ℝ) : ℝ := (1/(1-(t*x)^2) * x) * x

theorem atten_range {x : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hx : x ∈ Icc (-1:ℝ) 1) :
    t*x ∈ Ioo (-1:ℝ) 1 := by
  have h1 := denom_pos hx ht
  have h2 := denom_pos hx (show -t ∈ Ioo (-1:ℝ) 1 from
    ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  constructor <;> linarith

theorem scalar_identity {x : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) (hx : x ∈ Icc (-1:ℝ) 1) :
    (x^2/(1+t*x) + x^2/(1+ -t*x))/2 = scalarCurv t x := by
  have p := denom_pos hx ht
  have q := denom_pos hx (show -t ∈ Ioo (-1:ℝ) 1 from
    ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have eq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hs : a+b=2) :
      (x^2/a+x^2/b)/2 = (1/(a*b)*x)*x := by
    field_simp
    nlinarith [congrArg (fun s => s*x^2) hs]
  unfold scalarCurv
  rw [show 1-(t*x)^2 = (1+t*x)*(1+ -t*x) by ring]
  exact eq _ _ p q (by ring)

theorem Avg.scalar_derivs (v : Avg (-1)) (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun s => v.L (fun x => h (s*x))) (v.L (scalarSlope t)) t ∧
    HasDerivAt (fun s => v.L (scalarSlope s)) (v.L (scalarCurv t)) t := by
  obtain ⟨l,r,ht',sub⟩ := open_window ht
  have scale (s x : ℝ) : HasDerivAt (fun v => v*x) x s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const x
  let S := Icc l r ×ˢ Icc (-1:ℝ) 1
  have p : ContinuousOn (fun z : ℝ × ℝ => z.1*z.2) S :=
    (continuous_fst.mul continuous_snd).continuousOn
  have pos (z : ℝ × ℝ) (hz : z ∈ S) := atten_range (sub hz.1) hz.2
  constructor
  · apply v.hasDerivAt (f:=fun s x => h (s*x)) (g:=scalarSlope) _ _ ht'
    · intro s hs x hx
      exact (h_deriv (atten_range (sub hs) hx)).comp s (scale s x)
    · have a := (continuousOn_const.add p).log
        (fun z hz => (denom_pos hz.2 (sub hz.1)).ne')
      have b := (continuousOn_const.sub p).log
        (fun z hz => (sub_pos.mpr (pos z hz).2).ne')
      exact ((a.sub b).div_const 2).mul continuous_snd.continuousOn
  · apply v.hasDerivAt (f:=scalarSlope) (g:=scalarCurv) _ _ ht'
    · intro s hs x hx
      exact ((dh_deriv (atten_range (sub hs) hx)).comp s (scale s x)).mul_const x
    · have den (z : ℝ × ℝ) (hz : z ∈ S) : 1 - (z.1*z.2)^2 ≠ 0 := by
        have h1 := pos z hz
        have h2 := mul_pos (show 0 < 1+z.1*z.2 by linarith [h1.1])
          (sub_pos.mpr h1.2)
        nlinarith
      exact ((continuousOn_const.div (continuousOn_const.sub (p.pow 2)) den).mul
        continuous_snd.continuousOn).mul continuous_snd.continuousOn

def deficitSlope (M D : Sq ι) (t : ℝ) :=
  (gradient (M+t • D) D - gradient (M+(-t) • D) D)/2

theorem UniformAvg.atten_derivs (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (fun s => deficit M (s • D)) (deficitSlope M D t) t ∧
    HasDerivAt (deficitSlope M D) ((m.law p).L (scalarCurv t)) t := by
  have per (s : ℝ) (hs : s ∈ Ioo (-1:ℝ) 1) :
      HasDerivAt (fun u => entropyTrace (M+u • D)) (gradient (M+s • D) D) s ∧
      HasDerivAt (fun u => gradient (M+u • D) D) (m.metric (M+s • D) D) s := by
    obtain ⟨l,r,mem,sub⟩ := open_window hs
    have pos (u : ℝ) (hu : u ∈ Icc l r) := tilted_pos hm hp hn (sub hu)
    exact ⟨m.entropyTrace_deriv pos mem,m.gradient_deriv pos mem⟩
  have nt : -t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have d1 := (per t ht).1
  have d2 := (per (-t) nt).1.comp t (hasDerivAt_neg t)
  have d3 := (per t ht).2
  have d4 := (per (-t) nt).2.comp t (hasDerivAt_neg t)
  constructor
  · simpa only [deficit,deficitSlope,Function.comp_def,Pi.add_apply,neg_smul,sub_eq_add_neg,mul_neg_one]
      using ((d1.add d2).div_const 2).sub_const (entropyTrace M)
  · have eq : (m.law p).L (scalarCurv t) =
        (m.metric (M+t • D) D - m.metric (M+(-t) • D) D * (-1))/2 := by
      rw [m.law_contrast p ht,m.law_contrast p nt,mul_neg_one,sub_neg_eq_add,← map_add,
        div_eq_inv_mul,← smul_eq_mul,← map_smul]
      apply (m.law p).congr
      intro x hx
      simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,← div_eq_inv_mul]
      exact (scalar_identity ht hx).symm
    rw [eq]
    exact (d3.sub d4).div_const 2

theorem constant_on_segment (f : ℝ → ℝ) {b : ℝ} (hb : 0 < b)
    (hc : ContinuousOn f (Icc 0 b))
    (hd : ∀ x ∈ Ioo 0 b, HasDerivAt f 0 x) : f b = f 0 := by
  obtain ⟨x,hx,h⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hb hc hd
  rw [sub_zero,eq_div_iff hb.ne',zero_mul] at h
  exact sub_eq_zero.mp h.symm

/-- Equation (2), obtained without assuming a measurable spectral basis. -/
theorem UniformAvg.representation (m : UniformAvg) (p : Laws M D)
    (hm : M.PosDef) (hp : (M+D).PosSemidef) (hn : (M-D).PosSemidef)
    (ht : t ∈ Icc (-1:ℝ) 1) :
    deficit M (t • D) = (m.law p).L (fun x => h (t*x)) := by
  let v := m.law p
  let g (s : ℝ) := deficitSlope M D s - v.L (scalarSlope s)
  let f (s : ℝ) := deficit M (s • D) - v.L (fun x => h (s*x))
  have gd (s) (hs : s ∈ Ioo (-1:ℝ) 1) : HasDerivAt g 0 s := by
    simpa only [g,v,sub_self] using!
      ((m.atten_derivs p hm hp hn hs).2.sub (v.scalar_derivs hs).2)
  have g0 : g 0 = 0 := by
    have z : scalarSlope 0 = 0 := by funext x; simp [scalarSlope,dh]
    simp [g,deficitSlope,z]
  have ge (s) (hs : s ∈ Ioo (0:ℝ) 1) : g s = 0 := by
    have a (x) (hx : x ∈ Icc (0:ℝ) s) : x ∈ Ioo (-1:ℝ) 1 :=
      ⟨by linarith [hx.1],hx.2.trans_lt hs.2⟩
    exact (constant_on_segment g hs.1
      (fun x hx => (gd x (a x hx)).continuousAt.continuousWithinAt)
      (fun x hx => gd x (a x ⟨hx.1.le,hx.2.le⟩))).trans g0
  have fd (s) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt f 0 s := by
    have h' : s ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hs.1],hs.2⟩
    rw [← ge s hs]
    exact (m.atten_derivs p hm hp hn h').1.sub (v.scalar_derivs h').1
  have fc : ContinuousOn f (Icc (-1:ℝ) 1) :=
    (attenuation_cont hm hp hn).sub
      (v.continuousOn (F:=fun s x => h (s*x)) isCompact_Icc
        (h_cont.comp (continuous_fst.mul continuous_snd)).continuousOn)
  have f0 : f 0 = 0 := by simp [f,h_zero,deficit_zero,v.const]
  have fa : f |t| = 0 := by
    rcases (abs_nonneg t).eq_or_lt with z|lt
    · rw [← z,f0]
    have b := abs_le.mpr ht
    exact (constant_on_segment f lt
      (fc.mono (fun x hx => ⟨by linarith [hx.1],hx.2.trans b⟩))
      (fun x hx => fd x ⟨hx.1,hx.2.trans_le b⟩)).trans f0
  apply sub_eq_zero.mp
  change f t = 0
  rcases le_total 0 t with pt|nt
  · rwa [abs_of_nonneg pt] at fa
  · simpa only [f,abs_of_nonpos nt,neg_smul,deficit_neg,neg_mul,h_neg] using fa

end FormalResearch.Quantum.Erasure
