import FormalResearch.Quantum.OneNoise

/-!
# A matching lower example inside the original CQ class

The optimal denominator is exactly the same for arbitrary quantum
side systems as for two biased coins without side information.
The statement quantifies over the matrices and their dimensions;
the converse constructs honest normalized PSD branches.
-/

noncomputable section
namespace FormalResearch.Quantum.Erasure
open Matrix Real Set
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {M : Sq ι} {N : Sq κ} {t u x y : ℝ}

/-- The side state is the same conditional on either bit. -/
def coin (x : ℝ) (M : Sq ι) := ((1+x)/2) • M

omit [Fintype ι] [DecidableEq ι] in
theorem coin_sum (x : ℝ) (M : Sq ι) : coin x M + coin (-x) M = M := by
  rw [coin,coin,← add_smul,show (1+x)/2 + (1+ -x)/2 = (1:ℝ) by ring,one_smul]

omit [Fintype ι] [DecidableEq ι] in
theorem coin_diff (x : ℝ) (M : Sq ι) : coin x M - coin (-x) M = x • M := by
  rw [coin,coin,← sub_smul,show (1+x)/2 - (1+ -x)/2 = x by ring]

omit [Fintype ι] [DecidableEq ι] in
theorem coin_psd (hm : M.PosSemidef) (hx : x ∈ Ioo (0:ℝ) 1) :
    (coin x M).PosSemidef ∧ (coin (-x) M).PosSemidef :=
  ⟨hm.smul (by linarith [hx.1] : 0 ≤ (1+x)/2),
    hm.smul (by linarith [hx.2] : 0 ≤ (1+ -x)/2)⟩

theorem coin_deficit (hm : M.PosSemidef) (tm : M.trace = 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    deficit M (x • M) = h x := by
  have p : 0 < 1+x := by linarith [hx.1]
  have q : 0 < 1-x := sub_pos.mpr hx.2
  rw [deficit,show M + x • M = (1+x) • M by rw [add_smul,one_smul],
    show M - x • M = (1-x) • M by rw [sub_smul,one_smul],
    trace_scale hm p,trace_scale hm q,tm,Complex.one_re,h]
  ring

theorem coin_reading (hm : M.PosSemidef) (tm : M.trace = 1)
    (ht : t ∈ Ioo (0:ℝ) 1) (hx : x ∈ Ioo (0:ℝ) 1) :
    oneReading t (coin x M) (coin (-x) M) = kernel t x := by
  obtain ⟨a,b⟩ := coin_psd hm hx
  have e : (coin x M + coin (-x) M).trace = 1 := by rw [coin_sum,tm]
  have p : t*x ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos ht.1 hx.1,(mul_le_of_le_one_right ht.1.le hx.2.le).trans_lt ht.2⟩
  rw [one_reading_eq a b e ht,coin_sum,coin_diff,oneSignal,smul_smul,
    coin_deficit hm tm p,coin_deficit hm tm hx,kernel]

theorem coin_slack (hm : M.PosSemidef) (tm : M.trace = 1) (hn : N.PosSemidef)
    (tn : N.trace = 1) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    xorSlack (coin x M) (coin (-x) M) (coin y N) (coin (-y) N) = kernel x y := by
  obtain ⟨a,b⟩ := coin_psd hm hx
  obtain ⟨c,d⟩ := coin_psd hn hy
  have e : (coin x M + coin (-x) M).trace = 1 := by rw [coin_sum,tm]
  have f : (coin y N + coin (-y) N).trace = 1 := by rw [coin_sum,tn]
  have g : (M ⊗ₖ N).trace = 1 := by rw [trace_kronecker,tm,tn,one_mul]
  have p : x*y ∈ Ioo (0:ℝ) 1 :=
    ⟨mul_pos hx.1 hy.1,(mul_le_of_le_one_right hx.1.le hy.2.le).trans_lt hx.2⟩
  rw [xor_slack_eq a b e c d f,coin_sum,coin_sum,coin_diff,coin_diff,
    smul_kronecker,kronecker_smul,smul_smul,
    coin_deficit (hm.kronecker hn) g p,coin_deficit hm tm hx,coin_deficit hn tn hy,kernel]

def ValidCap (t u c : ℝ) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (P Q : Sq ι) (R S : Sq κ),
    P.PosSemidef → Q.PosSemidef → (P+Q).trace = 1 →
    R.PosSemidef → S.PosSemidef → (R+S).trace = 1 →
    oneReading t P Q * oneReading u R S ≤ c * xorSlack P Q R S

/-- This is optimality among *constant multiples of the product*
of the two specified readings, not among arbitrary estimators. -/
theorem one_noise_optimal (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) (c : ℝ) :
    ValidCap t u c ↔ probeCap t u ≤ c := by
  constructor
  · intro b
    apply (kernel_optimal ht hu c).mp
    intro x hx y hy
    let A : Sq Unit := 1
    have m : A.PosSemidef := PosSemidef.one
    have tr : A.trace = 1 := by simp [A,trace_one]
    obtain ⟨a,d⟩ := coin_psd m hx
    obtain ⟨e,f⟩ := coin_psd m hy
    have v := b Unit Unit _ _ _ _ a d (by rw [coin_sum,tr]) e f (by rw [coin_sum,tr])
    rw [coin_reading m tr ht hx,coin_reading m tr hu hy,coin_slack m tr m tr hx hy] at v
    exact v
  intro hc ι κ _ _ _ _ P Q R S hp hq tm hr hs tn
  have z := one_noise_bound hp hq tm hr hs tn ht hu
  have p := mul_nonneg (one_noise_erasure hp hq tm ht).1 (one_noise_erasure hr hs tn hu).1
  exact z.trans (mul_le_mul_of_nonneg_right hc
    (nonneg_of_mul_nonneg_right (p.trans z) (probeCap_pos ht hu)))

end FormalResearch.Quantum.Erasure
