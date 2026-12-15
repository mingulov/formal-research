import FormalResearch.Quantum.PetzChain

/-!
# The forward powered channel and the chain rule (V.7)

Equation (V.8) is a direct sum of powered blocks divided by the
trace of their sum, not a normalization of each branch individually.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {m : ℕ} {u : ℝ}

def tilted (m : ℕ) (A B : Sq ι) :=
  let v := 1/k m (cq A B)
  (v • (sandwich m (A+B) A)^m,v • (sandwich m (A+B) B)^m)

theorem tilted_state (s : State A B) (hm : 0 < m) :
    State (tilted m A B).1 (tilted m A B).2 := by
  have g := k_pos s hm
  have a := (sandwich_psd m (A+B) s.left).pow m
  have b := (sandwich_psd m (A+B) s.right).pow m
  have j := trace_real (a.add b).trace_nonneg
  dsimp only [tilted]
  refine ⟨a.smul (by positivity),b.smul (by positivity),?_⟩
  rw [← smul_add,trace_smul,← j,trace_add,Complex.add_re,← k_blocks,
    Complex.real_smul,← Complex.ofReal_mul,div_mul_cancel₀ _ g.ne',Complex.ofReal_one]

theorem unpower {c : ℝ} (hc : 0 < c) (ha : A.PosSemidef) (hm : 0 < m) :
    A = (weight m c)⁻¹ • root m ((1/c) • (A^m)) := by
  have a := weight_pos hc m
  have g := power_root (ha.smul a.le) hm
  rw [smul_pow,weight_power hc hm] at g
  rw [g,inv_smul_smul₀ a.ne']

theorem tilted_match (s : State A B) (hm : 0 < m) :
    Match m (tilted m A B).1 (tilted m A B).2 A B (weight m (k m (cq A B)))⁻¹ := by
  have i := k_pos s hm
  exact ⟨tilted_state s hm,s,inv_pos.mpr (weight_pos i _),
    unpower i (sandwich_psd m (A+B) s.left) hm,
    unpower i (sandwich_psd m (A+B) s.right) hm⟩

theorem Match.right_inverse (s : Match m P Q A B u) (hm : 0 < m) :
    tilted m A B = (P,Q) := by
  rw [tilted,s.zero,s.one,s.down_cost hm,smul_pow,smul_pow,
    root_power s.petz.left hm,root_power s.petz.right hm,one_div,
    inv_smul_smul₀ (pow_ne_zero _ s.pos.ne'),inv_smul_smul₀ (pow_ne_zero _ s.pos.ne')]

theorem tilted_surjective (s : State P Q) (hm : 0 < m) :
    tilted m (lifted m P Q).1 (lifted m P Q).2 = (P,Q) :=
  (lifted_match hm s).right_inverse hm

theorem hgt_V_7 (s : State P Q) (t : State R S) (hm : 1 < m) :
    let (A,B) := tilted m P Q
    let (C,D) := tilted m R S
    State A B ∧ State C D ∧
    entropy m (cq P Q) = up m (cq A B) ∧ entropy m (cq R S) = up m (cq C D) ∧
    entropy m (cq P Q) + entropy m (cq R S) =
      up m (cnot A B C D) + entropy m (cq (xorZero P Q R S) (xorOne P Q R S)) := by
  have n : 0 < m := by omega
  have a := tilted_match s n
  have b := tilted_match t n
  have e := a.chain b n
  rw [a.entropy_eq n,b.entropy_eq n] at e
  exact ⟨a.petz,b.petz,(a.entropy_eq n).symm,(b.entropy_eq n).symm,e⟩


end FormalResearch.Quantum.Renyi.Petz
