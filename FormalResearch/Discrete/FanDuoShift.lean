import FormalResearch.Discrete.FanDuoDilation

/-!
# A common positive margin at every degree

On a binary alphabet, H(j) - q^j is nondecreasing. One interior q
works at all degrees, including when the low row is absent or empty.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

structure DuoMargin (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (q : ℝ) : Prop where
  pos : 0 < q
  small : q < 1
  floor : ∀ j, 2 ≤ j → duoCurve j q < starMass j p R
  shift : ∀ j k, 2 ≤ j → j ≤ k → starMass j p R - starMass k p R ≤ q^j - q^k

theorem duo_flat (w : ∀ j, 2 ≤ j → starMass j p R = 1) : DuoMargin p R (1/2) := by
  have n : (0:ℝ) < 1/2 := by norm_num
  have l : (1:ℝ)/2 < 1 := by norm_num
  refine ⟨n,l,?_,?_⟩
  · intro j hj
    rw [w _ hj,duoCurve]
    linarith only [duo_powers (by omega : 1 < j) n l]
  intro j k a b
  rw [w _ a,w _ (a.trans b),sub_self]
  exact sub_nonneg.mpr (pow_le_pow_of_le_one n.le l.le b)

theorem duo_margin (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (t : Fintype.card V ≤ 2) : ∃ q, DuoMargin p R q := by
  obtain ⟨i,g⟩ := duo_row e t
  let q := tagRatio p R P i
  have n : 0 ≤ q := wide_nonneg p R hp _
  have l : q ≤ 1 := min_le_left _ _
  have f (j : ℕ) (hj : 2 ≤ j) : duoCurve j q ≤ starMass j p R := by
    have z := (boundary_trap j hp pl n l).1
    rw [boundaryFactor,if_pos hj] at z
    exact z.trans (duo_floor hj hp pl e g)
  rcases n.eq_or_lt with a|a
  · refine ⟨_,duo_flat fun j hj => le_antisymm (star_copy_value hj hp pl e).2.1 ?_⟩
    simpa [duoCurve,← a,zero_pow (by omega : j ≠ 0)] using f j hj
  rcases l.eq_or_lt with b|b
  · refine ⟨_,duo_flat fun j hj => le_antisymm (star_copy_value hj hp pl e).2.1 ?_⟩
    simpa [duoCurve,b] using f j hj
  refine ⟨q,a,b,fun j hj => (duo_premium hj hp pl a b).trans_le (duo_floor hj hp pl e g),?_⟩
  intro j k hj y
  rcases y.eq_or_lt with rfl|u
  · simp
  exact duo_drop hj u hp pl e g

theorem duo_shift_at (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (s : DuoMargin p R q) :
    ∃ x : ℝ, 0 < x ∧ x < q ∧
      (∀ j, 2 ≤ j → j ≤ d → starMass j p R ≤ min 1 (1-x+q^j)) ∧
      (∀ j, d ≤ j → 1-x+q^j ≤ starMass j p R) ∧ starMass d p R = 1-x+q^d := by
  let x := 1-starMass d p R+q^d
  have f := (star_copy_value hd hp pl e).2.1
  have g : 0 < x := add_pos_of_nonneg_of_pos (sub_nonneg.mpr f) (pow_pos s.pos _)
  have w : x < q := by
    have a := s.floor _ hd
    unfold duoCurve at a
    unfold x
    linarith only [a]
  refine ⟨x,g,w,?_,?_,by unfold x; ring⟩
  · intro j a b
    refine le_min (star_copy_value a hp pl e).2.1 ?_
    unfold x
    linarith only [s.shift _ _ a b]
  intro j h
  unfold x
  linarith only [s.shift _ _ hd h]

end FormalResearch.Discrete.Paths.Fan
