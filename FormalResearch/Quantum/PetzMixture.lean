import FormalResearch.Quantum.PetzBlank

/-!
# An entropy-preserving weight

Along a continuous path whose final cost dominates earlier ones,
mix with an erasure flag at a continuously varying weight. This
keeps the first cost constant; the other input is unchanged.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


theorem cnot_positive (s : State P Q) (t : State R S) (hm : 0 < m) :
    0 < upK m (cnot P Q R S) := by
  have a := lifted_match hm s
  have b := lifted_match hm t
  have i := a.pos
  have j := b.pos
  have e := k_pos (a.down.parity b.down) hm
  rw [a.combined_cost b] at e
  exact pos_of_mul_pos_right e (by positivity)

theorem mixture_weight {T D : ℝ} {k : ℝ → ℝ} (t : 0 ≤ T)
    (a : ContinuousOn k (Set.Icc 0 T)) (b : ∀ x ∈ Set.Icc 0 T, k x ≤ k T)
    (d : k T < D) :
    ∃ w : ℝ → ℝ, ContinuousOn w (Set.Icc 0 T) ∧ w T = 1 ∧
      ∀ x ∈ Set.Icc 0 T, 0 ≤ w x ∧ w x ≤ 1 ∧ w x*k x+(1-w x)*D = k T := by
  have p (x) (hx : x ∈ Set.Icc 0 T) : 0 < D-k x := sub_pos.mpr ((b x hx).trans_lt d)
  let w := fun x => (D-k T)/(D-k x)
  have f : ContinuousOn w (Set.Icc 0 T) :=
    continuousOn_const.div (continuousOn_const.sub a) (fun x hx => (p x hx).ne')
  refine ⟨w,f,div_self (p T ⟨t,le_rfl⟩).ne',?_⟩
  intro x hx
  have g := p x hx
  have h := b x hx
  dsimp only [w]
  refine ⟨div_nonneg (sub_nonneg.mpr d.le) g.le,(div_le_one g).mpr (by linarith),?_⟩
  field_simp
  ring

theorem interpolate_flag {T : ℝ} {P Q : ℝ → Sq ι} {w : ℝ → ℝ}
    (s : ∀ x ∈ Set.Icc 0 T, State (P x) (Q x)) (h : State R S)
    (c : ContinuousOn (fun x => upK m (cnot (P x) (Q x) R S)) (Set.Icc 0 T))
    (d : ContinuousOn w (Set.Icc 0 T))
    (e : ∀ x ∈ Set.Icc 0 T, 0 ≤ w x ∧ w x ≤ 1)
    (hm : 0 < m) :
    ContinuousOn (fun x => up m (cnot (flag (w x) (P x) blank) (flag (w x) (Q x) blank) R S))
      (Set.Icc 0 T) := by
  have g : ContinuousOn (fun x => upK m
      (cnot (flag (w x) (P x) blank) (flag (w x) (Q x) blank) R S)) (Set.Icc 0 T) := by
    refine ((d.mul c).add (((continuousOn_const (c := (1:ℝ))).sub d).mul
      (continuousOn_const (c := upK m (cnot blank blank R S))))).congr ?_
    intro x hx
    exact flag_cnot (e x hx).1 (e x hx).2 (s x hx) blank_fair.1 h hm
  refine (g.log ?_).div_const _
  intro x hx
  rw [flag_cnot (e x hx).1 (e x hx).2 (s x hx) blank_fair.1 h hm]
  have i := cnot_positive (s x hx) h hm
  have j := cnot_positive blank_fair.1 h hm
  have q := mul_nonneg (sub_nonneg.mpr (e x hx).2) j.le
  rcases (e x hx).1.eq_or_lt with l|l
  · rw [← l]; simpa using j.ne'
  · exact (add_pos_of_pos_of_nonneg (mul_pos l i) q).ne'

end FormalResearch.Quantum.Renyi.Petz
