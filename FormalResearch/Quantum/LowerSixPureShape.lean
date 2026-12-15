import FormalResearch.Quantum.LowerSixCompression

/-!
# Every fair pure-state channel saturates the dual shape

The ordinary trace equality for arbitrary spectral weights supplies
the common scale, including when both branches coincide.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {p r : ℝ}

theorem Side.balanced_parameter (s : Side A B p) (e : Balanced A B r)
    (r₀ : 0 ≤ r) (h₁ : 1 ≤ p) (h₂ : p ≤ 32) : r = pick p := by
  obtain ⟨i,j,k⟩ := moments_of_balanced s.norm e
  have g : h r = p := by
    rw [s.price,aggregate,i,j,k,h]
    ring
  obtain ⟨a,_,b⟩ := pick_spec h₁ h₂
  exact le_antisymm ((h_compare r₀ a).mp (g.trans b.symm).le)
    ((h_compare a r₀).mp (b.trans g.symm).le)

theorem Side.shape (s : Side A B p)
    (e : Commute (diagDual A B) (biasDual A B)) (h₁ : 1 ≤ p) (h₂ : p ≤ 32)
    (eq : ∃ t : ℝ, 0 ≤ t ∧ (biasDual A B)^2 = t • (diagDual A B)^2) :
    Balanced (dualA A B p) (dualB A B p) (pick (32/p)) := by
  obtain ⟨t,t₀,g⟩ := eq
  have f : Balanced (dualA A B p) (dualB A B p) t := by
    unfold dualA dualB
    refine ⟨(e.smul_left _).smul_right _,?_⟩
    rw [smul_pow,g,smul_pow,smul_comm]
  have hp := s.pos
  have a : 1 ≤ 32/p := (le_div_iff₀ hp).mpr (by linarith)
  have b : 32/p ≤ 32 := (div_le_iff₀ hp).mpr (by linarith)
  rwa [← s.dual.balanced_parameter f t₀ a b]

theorem pure_combined (P Q : Sq ι) :
    let Z := value (exponent 6) (half P+half Q)
    let A := total 6 (half P) (half Q)
    let B := bias 6 (half P) (half Q)
    A+B = Z*P*Z ∧ A-B = Z*Q*Z := by
  let Z := value (exponent 6) (half P+half Q)
  have a : ∀ X : Sq ι, (2:ℝ) • Renyi.sandwich 6 (half P+half Q) (half X) = Z*X*Z := by
    intro X
    change (2:ℝ) • (Z*((1/2:ℝ) • X)*Z) = Z*X*Z
    rw [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    norm_num
  dsimp only
  rw [(combined 6 (half P) (half Q)).1,(combined 6 (half P) (half Q)).2,a,a]
  exact ⟨rfl,rfl⟩

theorem pure_shape (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (pa : PureState P) (pb : PureState Q) (tp : P.trace = 1) (tq : Q.trace = 1) :
    DualShape (half P) (half Q) := by
  let A := total 6 (half P) (half Q)
  let B := bias 6 (half P) (half Q)
  let Z := value (exponent 6) (half P+half Q)
  have t : Fair P Q := ⟨hp,hq,tp,tq⟩
  have s := side t.hp t.hq t.tr
  obtain ⟨l,r⟩ := price_range t.hp t.hq t.tr
  apply s.shape (pure_reflects hp hq pa pb tp tq) l r
  have e : (Z*Z*P).trace = (Z*Z*Q).trace :=
    spectral_weights hp hq pa pb tp tq (fun x => x ^ exponent 6)
  obtain ⟨i,j⟩ := pure_combined P Q
  have g : (A+B).trace = (Z*Z*P).trace := by
    rw [show A+B = Z*P*Z from i,trace_mul_cycle]
  have f : (A-B).trace = (Z*Z*Q).trace := by
    rw [show A-B = Z*Q*Z from j,trace_mul_cycle]
  have h : (A+B).trace = (A-B).trace := g.trans (e.trans f.symm)
  have c : (A+B).trace ≠ 0 := by
    intro a
    have b : (A-B).trace = 0 := h.symm.trans a
    have z := s.plus.trace_eq_zero_iff.mp a
    have o := s.minus.trace_eq_zero_iff.mp b
    have k := s.priceEq
    rw [mass,z,o] at k
    norm_num at k
    linarith
  apply block_shape s.plus s.minus h c
  · rw [g,i]; exact pa.normalized Z
  · rw [f,j]; exact pb.normalized Z
  · rw [i]; exact pa.pressed Z _
  · rw [j]; exact pb.pressed Z _


end FormalResearch.Quantum.Renyi.Lower.Six
