import FormalResearch.Quantum.LowerFiveProfiles

/-!
# The two exact equality criteria

Expose both axes using only each input's quartic trace profile.
The two shape conditions are exchanged by the involution.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Five
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def Edge (p : ℝ) := p = 1 ∨ p = 16

def Symmetric (p d e : ℝ) := d = 0 ∧ e = width (pick p)
def Pure (p d e : ℝ) := e = 0 ∧ 4*d = p*width (pick (16/p))

def Optimal (p d e q f g : ℝ) :=
  Edge p ∨ Edge q ∨ (16 ≤ p*q ∧ Symmetric p d e ∧ Symmetric q f g) ∨
    (p*q ≤ 16 ∧ Pure p d e ∧ Pure q f g)

variable {p q z d e f g : ℝ}

theorem edge_iff (s : Feasible p d e) : width (pick p) = 0 ↔ Edge p := by
  obtain ⟨_,_,a⟩ := pick_spec s.low s.high
  constructor
  · intro l
    rcases mul_eq_zero.mp l with k|k
    · left
      rw [k] at a
      norm_num [h] at a
      exact a.symm
    · right
      rw [show pick p = 1 by linarith] at a
      norm_num [h] at a
      exact a.symm
  · rintro (k|k)
    · rw [k,width,pick,show (4+(1:ℝ))/5 = 1^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1)]
      norm_num
    · rw [k,width,pick,show (4+(16:ℝ))/5 = 2^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      norm_num

theorem edge_dual (hp : 0 < p) : Edge (16/p) ↔ Edge p := by
  unfold Edge
  rw [div_eq_iff hp.ne',div_eq_iff hp.ne']
  constructor <;> rintro (h|h)
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

theorem sym_dual (hp : 0 < p) :
    Symmetric (16/p) (4*e/p) (4*d/p) ↔ Pure p d e := by
  unfold Symmetric Pure
  rw [div_eq_iff hp.ne',div_eq_iff hp.ne',mul_comm _ p]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

theorem pure_dual (hp : 0 < p) :
    Pure (16/p) (4*e/p) (4*d/p) ↔ Symmetric p d e := by
  rw [← sym_dual (by positivity : 0 < 16/p),show 16/(16/p) = p by field_simp,
    show 4*(4*d/p)/(16/p) = d by field_simp; ring,
    show 4*(4*e/p)/(16/p) = e by field_simp; ring]

theorem optimal_dual (hp : 0 < p) (hq : 0 < q) :
    Optimal (16/p) (4*e/p) (4*d/p) (16/q) (4*g/q) (4*f/q) ↔
      Optimal p d e q f g := by
  have a : 16 ≤ 16/p*(16/q) ↔ p*q ≤ 16 := by
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos hp hq)]
    constructor <;> intro t <;> linarith
  have b : 16/p*(16/q) ≤ 16 ↔ 16 ≤ p*q := by
    rw [div_mul_div_comm,div_le_iff₀ (mul_pos hp hq)]
    constructor <;> intro t <;> linarith
  simp only [Optimal,edge_dual hp,edge_dual hq,a,b,sym_dual hp,sym_dual hq,
    pure_dual hp,pure_dual hq]
  tauto

theorem exact_low (s : Feasible p d e) (r : Feasible q f g)
    (m : 15*(z-1) = (p-1)*(q-1)+25*rawGap d e f g) (l : 16 ≤ p*q) :
    z = h (pick p*pick q) ↔ Optimal p d e q f g := by
  have a := (pick_spec s.low s.high).2.2
  have b := (pick_spec r.low r.high).2.2
  have v := bsc_identity (pick p) (pick q)
  rw [a,b] at v
  have i : Feasible (h (pick p)) d e := a.symm ▸ s
  have j : Feasible (h (pick q)) f g := b.symm ▸ r
  have n := s.parameters.characterize r.parameters i j (by rwa [a,b])
  rw [Equality,a,b,edge_iff s,edge_iff r,show p*q = 16 ↔ p*q ≤ 16 from
    ⟨fun h => h.le,fun h => le_antisymm h l⟩] at n
  have eq : z = h (pick p*pick q) ↔ rawGap d e f g = 2*width (pick p)*width (pick q) := by
    constructor <;> intro t <;> linarith
  rw [eq,n]
  unfold Optimal Symmetric Pure
  tauto

theorem exact_high (s : Feasible p d e) (r : Feasible q f g)
    (m : 15*(z-1) = (p-1)*(q-1)+25*rawGap d e f g) (l : p*q ≤ 16) :
    z = p*q*h (pick (16/p)*pick (16/q))/16 ↔ Optimal p d e q f g := by
  have hp : 0 < p := by linarith [s.low]
  have hq : 0 < q := by linarith [r.low]
  have mn : 15*(16*z/(p*q)-1) = (16/p-1)*(16/q-1) +
      25*rawGap (4*e/p) (4*d/p) (4*g/q) (4*f/q) := by
    unfold rawGap at m ⊢
    field_simp
    linarith
  have pr : 16 ≤ 16/p * (16/q) := by
    rw [div_mul_div_comm,le_div_iff₀ (mul_pos hp hq)]
    linarith
  rw [← optimal_dual hp hq,← exact_low s.dual r.dual mn pr,
    div_eq_iff (mul_pos hp hq).ne']
  constructor <;> intro h <;> linarith

end FormalResearch.Quantum.Renyi.Lower.Five
