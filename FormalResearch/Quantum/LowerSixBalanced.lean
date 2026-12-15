import FormalResearch.Quantum.LowerSixProjected
import FormalResearch.Quantum.LowerFiveBalanced

/-!
# Rigidity of the symmetric sixth-order profile

The two Gram slacks vanish at full saturation. The first
commutator test and the even cubic recover the two matrix equations,
including at singular normalizers.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {r : ℝ}

omit [DecidableEq ι] in
theorem commutes_of_zero (ha : A.IsHermitian) (hb : B.IsHermitian)
    (e : errorA A B = 0) : Commute A B := by
  have g : 0 ≤ g₃ A B := by rw [← g_three ha hb]; exact (gram_nonneg _).1
  have three : g₃ A B = 0 := by
    unfold g₃ at g ⊢
    unfold errorA at e
    linarith [(spread_nn ha hb).1]
  have com := sub_eq_zero.mp ((gram_nonneg _).2 ((g_three ha hb).trans three))
  apply sub_eq_zero.mp
  apply (gram_nonneg (A*B-B*A)).2
  rw [commutator_trace ha hb]
  have hc : v A B = u A B := by
    unfold v u
    rw [← com]
  rw [hc,sub_self,mul_zero]

theorem balanced_of_zero (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef)
    (e : errorA A B = 0) (f : evenCubic A B r = 0) : Balanced A B r := by
  have ab := commutes_of_zero ha hb e
  have a : B*A*B = A*B*B := by rw [ab.symm.eq]
  have b : B*B*A = A*B*B := by rw [Matrix.mul_assoc,ab.symm.eq,← Matrix.mul_assoc,a]
  unfold evenCubic at f
  rw [a,b] at f
  let T := B^2-r • (A^2)
  have at₀ : A*T = 0 := by
    have e : (3:ℝ) • (A*T) = 0 := by
      rw [show T = B^2-r • (A^2) from rfl,Matrix.mul_sub,Matrix.mul_smul,smul_sub,
        smul_smul,sq,sq,← Matrix.mul_assoc,← Matrix.mul_assoc]
      rw [show (3:ℝ) • (A*B*B) = A*B*B+A*B*B+A*B*B by module]
      exact f
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  have bt := contrast_kernel hp hn at₀
  have ht : Tᴴ = T := by
    simp only [T,conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_pow,
      ha.eq,hb.eq]
  refine ⟨ab,sub_eq_zero.mp ?_⟩
  change T = 0
  apply (gram_nonneg T).2
  rw [ht]
  conv_lhs => arg 1; arg 1; lhs; unfold T
  rw [Matrix.sub_mul,Matrix.smul_mul,sq,sq,Matrix.mul_assoc,bt,Matrix.mul_zero,
    Matrix.mul_assoc,at₀,Matrix.mul_zero,smul_zero,sub_zero,trace_zero,Complex.zero_re]

theorem balanced_of_tight (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hp : (A+B).PosSemidef) (hn : (A-B).PosSemidef) (n : (A^6).trace.re = 1)
    (r0 : 0 < r) (eq : h r = 1+six A B)
    (m : second A B = r) (q : sixQ A B = r^3) : Balanced A B r := by
  have a := even_identity ha hb r
  have b := (gram_nonneg (evenCubic A B r)).1
  obtain ⟨i,j⟩ := errors_nn ha hb
  rw [aggregate,m,q,h] at eq
  have g : fourth A B = r^2 := by linarith
  rw [n,m,g] at a
  have z : 0 ≤ 3*r*errorA A B := by positivity
  apply balanced_of_zero ha hb hp hn
  · apply (mul_eq_zero.mp (show 3*r*errorA A B = 0 by linarith)).resolve_left
    positivity
  · apply (gram_nonneg _).2
    linarith

theorem original_balanced (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    Balanced (total 6 P Q) (bias 6 P Q) r ↔ Balanced (P+Q) (P-Q) r := by
  constructor
  · intro l
    let A := total 6 P Q
    let B := bias 6 P Q
    let M := P+Q
    let D := P-Q
    let R := value (-(exponent 6)) M
    have e : A^6 = M := sandwich_scale (hp.add hq) (by decide)
    have am : Commute M A := e ▸ (Commute.refl A).pow_left 6
    have bm : Commute M B := e ▸ l.1.pow_left 6
    have ra : R*A*R = M := total_recover (hp.add hq) _
    have rb : R*B*R = D := undo (hp.add hq) (hp.isHermitian.sub hq.isHermitian)
      (branches hp hq).1 (branches hp hq).2 _
    have g : Balanced (R*A*R) (R*B*R) r := transport l (am.cfc_real _) (bm.cfc_real _)
    rwa [ra,rb] at g
  · intro l
    exact transport l (value_self _ _) (l.1.cfc_real _)



theorem moments_of_balanced (n : (A^6).trace.re = 1) (k : Balanced A B r) :
    second A B = r ∧ fourth A B = r^2 ∧ sixQ A B = r^3 := by
  obtain ⟨v,w,y,z⟩ := commute_words k.1
  have t : (A*A*A*A*A*A).trace.re = 1 := by
    simpa only [pow_succ,pow_zero,Matrix.one_mul] using n
  have a : sixU A B = r := by
    rw [sixU,Matrix.mul_assoc (A*A*A*A) B B,← sq B,k.2,Matrix.mul_smul,trace_smul,
      Complex.smul_re,smul_eq_mul,sq,← Matrix.mul_assoc,t,mul_one]
  have b : sixX A B = r^2 := by
    rw [sixX,Matrix.mul_assoc (A*A*B*B) B B,← sq B,k.2,Matrix.mul_smul,trace_smul,
      Complex.smul_re,smul_eq_mul,sq,← Matrix.mul_assoc,rotate_aabbaa,
      show (A*A*A*A*B*B).trace.re = r from a,sq]
  have c : sixQ A B = r^3 := by
    have q : sixQ A B = ((B^2)^3).trace.re := by
      simp only [sixQ,pow_succ,pow_zero,Matrix.one_mul,← Matrix.mul_assoc]
    rw [q,k.2,smul_pow,← pow_mul,trace_smul,Complex.smul_re,smul_eq_mul,n,mul_one]
  unfold second fourth
  rw [v,w,y,z,a,b,c]
  exact ⟨by ring,by ring,rfl⟩


end FormalResearch.Quantum.Renyi.Lower.Six
