import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert

/-!
# Sharp binary erasure bound on arbitrary finite classical side systems

We do not expand entropy in a series. For fixed attenuation y, the second
derivative of log(2) h(xy) - h(y) h(x), divided by h''(x), decreases
strictly on (0,1). Four applications of the mean value theorem give a
strict gap in the interior, including the equality classification for
arbitrary finite laws. This argument needs neither uniform bit marginals
nor positive mass at every outcome.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Set Real

def h (x : ℝ) : ℝ := ((1+x) * log (1+x) + (1-x) * log (1-x))/2

def dh (x : ℝ) : ℝ := (log (1+x) - log (1-x))/2

theorem h_zero : h 0 = 0 := by simp [h]

theorem h_one : h 1 = log 2 := by
  unfold h
  rw [show (1:ℝ)+1 = 2 by norm_num,sub_self,zero_mul,add_zero]
  ring

theorem h_neg (x : ℝ) : h (-x) = h x := by
  unfold h
  rw [← sub_eq_add_neg,sub_neg_eq_add,add_comm ((1-x)*_)]

theorem h_abs (x : ℝ) : h |x| = h x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx,h_neg]

theorem h_cont : Continuous h := by
  exact ((Real.continuous_mul_log.comp (continuous_const.add continuous_id')).add
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id'))).div_const 2

theorem h_deriv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt h (dh x) x := by
  have hp : 1 + x ≠ 0 := by linarith [hx.1]
  have hm : 1 - x ≠ 0 := by linarith [hx.2]
  have a := (Real.hasDerivAt_mul_log hp).comp x ((hasDerivAt_id' x).const_add 1)
  have b := (Real.hasDerivAt_mul_log hm).comp x ((hasDerivAt_id' x).const_sub 1)
  convert! (a.add b).div_const 2 using 1
  unfold dh
  ring

theorem dh_deriv {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt dh (1/(1-x^2)) x := by
  have hp : 1 + x ≠ 0 := by linarith [hx.1]
  have hm : 1 - x ≠ 0 := by linarith [hx.2]
  have hs : 1 - x^2 ≠ 0 := by
    have v := mul_pos (show 0 < 1+x by linarith [hx.1]) (show 0 < 1-x by linarith [hx.2])
    nlinarith
  have a := ((hasDerivAt_id' x).const_add 1).log hp
  have b := ((hasDerivAt_id' x).const_sub 1).log hm
  convert! (a.sub b).div_const 2 using 1
  rw [show (1-x^2) = (1+x)*(1-x) by ring]
  field_simp
  <;> ring

/-- A nonpositive interior value forces the curvature to go from
nonpositive to nonnegative somewhere in the open interval. -/
theorem curvature_crossing (f g k : ℝ → ℝ)
    (fc : Continuous f) (f0 : f 0 = 0) (f1 : f 1 = 0) (g0 : g 0 = 0)
    (fg : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (g t) t)
    (gk : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt g (k t) t)
    {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (fx : f x ≤ 0) :
    ∃ r s : ℝ, 0 < r ∧ r < s ∧ s < 1 ∧ k r ≤ 0 ∧ 0 ≤ k s := by
  obtain ⟨a,ha,ea⟩ := exists_hasDerivAt_eq_slope f g hx.1 fc.continuousOn
    (fun t ht => fg t ⟨ht.1,ht.2.trans hx.2⟩)
  obtain ⟨b,hb,eb⟩ := exists_hasDerivAt_eq_slope f g hx.2 fc.continuousOn
    (fun t ht => fg t ⟨hx.1.trans ht.1,ht.2⟩)
  have ga : g a ≤ 0 := by
    rw [ea,f0,sub_zero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg fx hx.1.le
  have gb : 0 ≤ g b := by
    rw [eb,f1]
    exact div_nonneg (sub_nonneg.mpr fx) (sub_nonneg.mpr hx.2.le)
  have ha1 := ha.2.trans hx.2
  obtain ⟨r,hr,er⟩ := exists_hasDerivAt_eq_slope g k ha.1
    (fun t ht => (gk t ⟨ht.1,ht.2.trans_lt ha1⟩).continuousAt.continuousWithinAt)
    (fun t ht => gk t ⟨ht.1.le,ht.2.trans ha1⟩)
  have hab := ha.2.trans hb.1
  obtain ⟨s,hs,es⟩ := exists_hasDerivAt_eq_slope g k hab
    (fun t ht => (gk t ⟨ha.1.le.trans ht.1,ht.2.trans_lt hb.2⟩).continuousAt.continuousWithinAt)
    (fun t ht => gk t ⟨ha.1.le.trans ht.1.le,ht.2.trans hb.2⟩)
  refine ⟨r,s,hr.1,hr.2.trans hs.1,hs.2.trans hb.2,?_,?_⟩
  · rw [er,g0,sub_zero,sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg ga ha.1.le
  · rw [es]
    exact div_nonneg (sub_nonneg.mpr (ga.trans gb)) (sub_nonneg.mpr hab.le)

private theorem square_lt {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : x^2 < 1 := by
  nlinarith [hx.1,hx.2]

private theorem scaled_interior {t y : ℝ} (ht : t ∈ Ico (0:ℝ) 1)
    (hy : y ∈ Ioo (0:ℝ) 1) : t*y ∈ Ioo (-1:ℝ) 1 := by
  constructor
  · linarith [mul_nonneg ht.1 hy.1.le]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hy.2.le),ht.2]

private theorem scale_deriv (t y : ℝ) :
    HasDerivAt (fun x : ℝ => x*y) y t := by
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const y

/-- Strict scalar gap everywhere off the three erasure abscissae. -/
theorem h_strict {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    h x * h y < log 2 * h (x*y) := by
  let f (t : ℝ) := log 2 * h (t*y) - h t * h y
  let g (t : ℝ) := log 2 * (dh (t*y) * y) - dh t * h y
  let k (t : ℝ) := log 2 * ((1/(1-(t*y)^2) * y) * y) - (1/(1-t^2)) * h y
  have fc : Continuous f := (continuous_const.mul
    (h_cont.comp (continuous_id'.mul continuous_const))).sub (h_cont.mul continuous_const)
  have f0 : f 0 = 0 := by simp [f,h_zero]
  have f1 : f 1 = 0 := by simp [f,h_one]
  have g0 : g 0 = 0 := by simp [g,dh]
  have fg (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivAt f (g t) t := by
    have a := (h_deriv (scaled_interior ⟨ht.1.le,ht.2⟩ hy)).comp t (scale_deriv t y)
    have b := h_deriv (show t ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [ht.1],ht.2⟩)
    exact (a.const_mul (log 2)).sub (b.mul_const (h y))
  have gk (t) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt g (k t) t := by
    have a := (dh_deriv (scaled_interior ht hy)).comp t (scale_deriv t y)
    have b := dh_deriv (show t ∈ Ioo (-1:ℝ) 1 from ⟨by linarith [ht.1],ht.2⟩)
    exact ((a.mul_const y).const_mul (log 2)).sub (b.mul_const (h y))
  by_contra! hle
  obtain ⟨r,s,hr,hrs,hs,kr,ks⟩ := curvature_crossing f g k fc f0 f1 g0 fg gk hx
    (sub_nonpos.mpr hle)
  have hr' : r ∈ Ico (0:ℝ) 1 := ⟨hr.le,hrs.trans hs⟩
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨(hr.trans hrs).le,hs⟩
  have pos (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : 0 < 1-(t*y)^2 := by
    exact sub_pos.mpr (square_lt ⟨mul_nonneg ht.1 hy.1.le,(scaled_interior ht hy).2⟩)
  have scaled (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) :
      k t * (1-t^2) * (1-(t*y)^2) = log 2 * y^2 * (1-t^2) - h y * (1-(t*y)^2) := by
    have p := pos t ht
    have q := sub_pos.mpr (square_lt ht)
    have shift (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
        (log 2 * (1/b*y*y) - 1/a*h y)*a*b = log 2 * y^2*a - h y*b := by
      field_simp
      <;> ring
    exact shift _ _ q p
  have a := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg kr (sub_pos.mpr (square_lt hr')).le) (pos r hr').le
  have b := mul_nonneg (mul_nonneg ks (sub_pos.mpr (square_lt hs')).le) (pos s hs').le
  rw [scaled r hr'] at a
  rw [scaled s hs'] at b
  have diff : 0 < log 2 * y^2 * (s^2-r^2) * (1-y^2) :=
    mul_pos (mul_pos (mul_pos (Real.log_pos (by norm_num)) (pow_pos hy.1 _))
      (by nlinarith [mul_pos (sub_pos.mpr hrs) (add_pos (hr.trans hrs) hr)]))
      (sub_pos.mpr (square_lt ⟨hy.1.le,hy.2⟩))
  linarith only [diff,mul_nonpos_of_nonpos_of_nonneg a (pos s hs').le,
    mul_nonneg b (pos r hr').le]

def Endpoint (x : ℝ) : Prop := x = 0 ∨ |x| = 1

theorem h_endpoint {x : ℝ} (hx : Endpoint x) (y : ℝ) :
    h x * h y = log 2 * h (x*y) := by
  rcases hx with rfl|hx
  · simp [h_zero]
  · rw [← h_abs x,← h_abs (x*y),abs_mul,hx,h_one,one_mul,h_abs]

theorem h_product {x y : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    h x * h y ≤ log 2 * h (x*y) ∧
    (h x * h y = log 2 * h (x*y) ↔ Endpoint x ∨ Endpoint y) := by
  by_cases a : Endpoint x
  · exact ⟨(h_endpoint a y).le,iff_of_true (h_endpoint a y) (Or.inl a)⟩
  by_cases b : Endpoint y
  · have eq := h_endpoint b x
    rw [mul_comm (h y),mul_comm y] at eq
    exact ⟨eq.le,iff_of_true eq (Or.inr b)⟩
  have inside {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1) (e : ¬Endpoint t) : |t| ∈ Ioo (0:ℝ) 1 :=
    ⟨abs_pos.mpr (fun z => e (Or.inl z)),
      (abs_le.mpr ht).lt_of_ne (fun z => e (Or.inr z))⟩
  have hlt := h_strict (inside hx a) (inside hy b)
  rw [← abs_mul,h_abs,h_abs,h_abs] at hlt
  exact ⟨hlt.le,iff_of_false hlt.ne (not_or.mpr ⟨a,b⟩)⟩

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- At each positive-mass observation the posterior is either a fair
coin or deterministic. A zero-mass observation puts no restriction on x. -/
def IsErasure (p x : ι → ℝ) : Prop := ∀ i, 0 < p i → Endpoint (x i)

/-- The deficit from one bit of conditional entropy, in nats. The
conditional probability of bit zero at outcome i is (1 + x i)/2. -/
def bitDeficit (p x : ι → ℝ) : ℝ := ∑ i, p i * h (x i)

/-- Independence multiplies both masses and conditional biases. -/
def xorDeficit (p x : ι → ℝ) (q y : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * q j * h (x i * y j)

/-- Sharp finite classical erasure bound with equality, in deficit
form. The result is homogeneous in each family of masses; in particular
it covers probability distributions without a normalization hypothesis. -/
theorem finite_erasure (p x : ι → ℝ) (q y : κ → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, x i ∈ Icc (-1:ℝ) 1)
    (hq : ∀ j, 0 ≤ q j) (hy : ∀ j, y j ∈ Icc (-1:ℝ) 1) :
    bitDeficit p x * bitDeficit q y ≤ log 2 * xorDeficit p x q y ∧
    (bitDeficit p x * bitDeficit q y = log 2 * xorDeficit p x q y ↔
      IsErasure p x ∨ IsErasure q y) := by
  let d (i : ι) (j : κ) := p i * q j * (log 2 * h (x i * y j) - h (x i) * h (y j))
  have dn (i j) : 0 ≤ d i j := mul_nonneg (mul_nonneg (hp i) (hq j))
    (sub_nonneg.mpr (h_product (hx i) (hy j)).1)
  have row (i) : 0 ≤ ∑ j, d i j := Finset.sum_nonneg fun j _ => dn i j
  have eq : log 2 * xorDeficit p x q y - bitDeficit p x * bitDeficit q y =
      ∑ i, ∑ j, d i j := by
    unfold bitDeficit xorDeficit
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold d
    ring
  constructor
  · rw [← sub_nonneg,eq]
    exact Finset.sum_nonneg fun i _ => row i
  rw [eq_comm,← sub_eq_zero,eq]
  constructor
  · intro z
    by_cases hpx : IsErasure p x
    · exact Or.inl hpx
    right
    unfold IsErasure at hpx
    push Not at hpx
    obtain ⟨i,hi,ex⟩ := hpx
    intro j hj
    have r := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => row i)).mp z i (Finset.mem_univ _)
    have t := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => dn i j)).mp r j (Finset.mem_univ _)
    have v := (mul_eq_zero.mp t).resolve_left (mul_pos hi hj).ne'
    exact ((h_product (hx i) (hy j)).2.mp (sub_eq_zero.mp v).symm).resolve_left ex
  · intro er
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rcases (hp i).eq_or_lt with z|pi
    · simp [d,← z]
    rcases (hq j).eq_or_lt with z|qj
    · simp [d,← z]
    have v := (h_product (hx i) (hy j)).2.mpr (er.imp (fun t => t i pi) (fun t => t j qj))
    unfold d
    rw [v,sub_self,mul_zero]

end FormalResearch.Quantum.Erasure
