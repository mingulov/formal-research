import FormalResearch.Discrete.FanRectLeft

/-!
# Paying pins meeting any active later slot

One scalar clip pays every nonempty selection of later slots, even
if the entire earlier tuple is also observed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}

def rightLaw (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (U J : Finset I) (x : I → V) :=
  block (fun j => if j ∈ J then restrictLaw (p 0) (common R U x) else p 0)

theorem right_charge (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (U J s : Finset I) (x b : I → V) :
    volume p R U x ^ (s ∩ J).card * (rightLaw p R U J x).mass (onSet s b) ≤
      (iid I (p 0)).mass (onSet s b) := by
  have g : volume p R U x ^ (s ∩ J).card = ∏ j ∈ s, if j ∈ J then volume p R U x else 1 := by
    rw [prod_ite_mem]
    simp
  rw [rightLaw,iid,onSet_prob,onSet_prob,g,← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro j _
    apply mul_nonneg _ (Law.nn _ _)
    split
    · exact volume_nn _ _ _ _
    · norm_num
  intro j _
  by_cases h : j ∈ J
  · simp only [h,↓reduceIte,volume,restricted_atom]
    split <;> simp [Law.nn]
  · simp [h]

theorem right_cost_at {W : ℝ} (U J s : Finset I) (h : 2 ≤ J.card) (hp : 0 < Paths.density p R)
    (e : 1 ≤ (s ∩ J).card) (x b : I → V)
    (low : W ≤ normal J.card p R U) :
    W * (Paths.density p R ^ (U.card * (s ∩ J).card) *
      ((leftLaw J.card p R U).p x * (rightLaw p R U J x).mass (onSet s b))) ≤
      (iid I (p 1)).p x * (iid I (p 0)).mass (onSet s b) := by
  have g : Paths.density p R ^ (U.card * (s ∩ J).card) * loadAt J.card p R U x ≤
      volume p R U x ^ (s ∩ J).card := by
    have q := clip_le (d:=J.card)
      (div_nonneg (volume_nn p R U x) (pow_nonneg hp.le U.card)) e
      (card_le_card inter_subset_right)
    rw [div_pow,le_div_iff₀ (pow_pos (pow_pos hp _) _),mul_comm,← pow_mul] at q
    exact q
  have v := (mul_le_mul_of_nonneg_right g ((rightLaw p R U J x).mass_nonneg (onSet s b))).trans
    (right_charge p R U J s x b)
  have f := (mul_le_mul_of_nonneg_right low
    ((leftLaw J.card p R U).nn x)).trans_eq (leftLaw_atom h hp U x)
  have q := mul_le_mul_of_nonneg_left v ((iid I (p 1)).nn x)
  have z := mul_le_mul_of_nonneg_right f
    (mul_nonneg (pow_nonneg hp.le (U.card*(s ∩ J).card)) ((rightLaw p R U J x).mass_nonneg (onSet s b)))
  linarith only [q,z]

theorem right_cost (U J s : Finset I) (h : 2 ≤ J.card) (hp : 0 < Paths.density p R)
    (e : 1 ≤ (s ∩ J).card) (x b : I → V) :
    retained J.card * (Paths.density p R ^ (U.card * (s ∩ J).card) *
      ((leftLaw J.card p R U).p x * (rightLaw p R U J x).mass (onSet s b))) ≤
      (iid I (p 1)).p x * (iid I (p 0)).mass (onSet s b) :=
  right_cost_at U J s h hp e x b (normal_lower h hp U)

def rectLaw (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (U J : Finset I) :=
  joint (leftLaw J.card p R U) (rightLaw p R U J)

theorem rect_valid {A : Pattern 2 I E} {U J : Finset I} (r : Rectangle A U J)
    (h : 2 ≤ J.card) (hp : 0 < Paths.density p R) (z : Assignment 2 I V)
    (hz : 0 < (rectLaw p R U J).p z) : fits A R z := by
  obtain ⟨⟨x,w⟩,s,rfl⟩ := (draw (leftLaw J.card p R U) (rightLaw p R U J)).preimage_pos
    (fun z => sides z.1 z.2) z hz
  obtain ⟨x₀,w₀⟩ := draw_pos.mp s
  rw [← scan_parents]
  intro i j ij
  rw [r.2.2] at ij
  split at ij
  · rename_i v
    have g := block_support w₀ j
    simp only [v,↓reduceIte] at g
    exact ((restrict_pos (volume_pos h hp x₀) _).mp g).2 i ij
  · simp at ij

end FormalResearch.Discrete.Paths.Fan
