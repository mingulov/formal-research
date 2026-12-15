import FormalResearch.Discrete.FanNormalizer

/-!
# One supported law for both kinds of pins

Draw earlier labels from the clipped two-score tilt. Conditional
on those labels, active later slots use the boosted restriction;
isolated slots remain independent samples from the original law.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}
variable (hs : 2 ≤ U.card) (hd : 2 ≤ d) (hp : 0 < Paths.density p R) (pl : Paths.density p R < 1)

def firstPair (U : Finset I) (hd : 2 ≤ d) (hp : 0 < Paths.density p R) :=
  tilt (iid I (p 1)) (loadPair p R U d) (loadPair_nn hd hp U)

def nextPair (U : Finset I) (hd : 2 ≤ d) (hp : 0 < Paths.density p R) (x : I → V) :=
  tilt (p 0) (available p R U (rear p R U.card d) x)
    (available_nn _ _ _ (fun _ => (boosted_price _ hd hp _).1.le) _)

def otherPair (U : Finset I) (hd : 2 ≤ J.card) (hp : 0 < Paths.density p R) (x : I → V) :=
  block (fun j => if j ∈ J then nextPair U hd hp x else p 0)

def samplerPair (U : Finset I) (hd : 2 ≤ J.card) (hp : 0 < Paths.density p R) :=
  joint (firstPair U hd hp) (otherPair U hd hp)

include hs hd hp pl in
theorem first_atom (x : I → V) :
    normalPair p R U d * (firstPair U hd hp).p x = (iid I (p 1)).p x * loadPair p R U d x := by
  have a := normalPair_pos hs hd hp pl
  unfold firstPair tilt
  unfold normalPair at *
  rw [dif_pos a]
  exact mul_div_cancel₀ _ a.ne'

include hs hd hp pl in
theorem late_pos {x : I → V} (a : 0 < (firstPair U hd hp).p x) :
    0 < late p R U d x := by
  have n := normalPair_pos hs hd hp pl
  have b := ((tilt_pos (hq:=loadPair_nn hd hp U) n x).mp a).2
  exact b.trans_le ((min_le_left _ _).trans (early_late hp U d x))

include hd hp in
omit [Fintype I] [DecidableEq I] in
theorem next_atom (U : Finset I) {x : I → V} (a : 0 < late p R U d x) (y : V) :
    (Paths.density p R ^ U.card * late p R U d x) * (nextPair U hd hp x).p y =
      if common R U x y then rear p R U.card d y * (p 0).p y else 0 := by
  unfold nextPair tilt
  unfold late score at *
  rw [dif_pos a]
  change _ * ((p 0).p y * available p R U (rear p R U.card d) x y / _) = _
  unfold available at *
  split
  · field_simp
  · simp

include hs hp pl in
theorem pair_supported {A : Pattern 2 I E} (r : Rectangle A U J) (hd : 2 ≤ J.card)
    (z : Assignment 2 I V) (hz : 0 < (samplerPair U hd hp).p z) : fits A R z := by
  obtain ⟨⟨x,w⟩,s,rfl⟩ := (draw (firstPair U hd hp) (otherPair U hd hp)).preimage_pos
    (fun z => sides z.1 z.2) z hz
  obtain ⟨x₀,w₀⟩ := draw_pos.mp s
  rw [← scan_parents]
  intro i j ij
  rw [r.2.2] at ij
  split at ij
  · rename_i v
    have g := block_support w₀ j
    simp only [v,↓reduceIte] at g
    have h := late_pos hs hd hp pl x₀
    have t := mul_pos (mul_pos (pow_pos hp U.card) h) g
    rw [next_atom hd hp U h] at t
    split at t
    · rename_i u; exact u i ij
    · exact (lt_irrefl _ t).elim
  · simp at ij

end FormalResearch.Discrete.Paths.Fan
