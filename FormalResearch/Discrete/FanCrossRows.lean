import FormalResearch.Discrete.FanPrepaidPair

/-!
# Balancing both sides of the average

Match every strictly high and strictly low letter at their product
of deficits. The total deficit pays for every nonflat row once.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


omit [Fintype V] in
theorem rowFee_zero (i : V) : rowFee i 0 = 0 := by ext; simp [rowFee]

theorem rowFee_sum (f : V → ℝ) : ∑ i, rowFee i (f i) = f := by
  ext i
  simp [Finset.sum_apply,rowFee]

theorem cross_sum (u v h l : V → ℝ) (e : ∑ i, u i = ∑ i, v i) :
    (∑ i, ∑ j, (rowFee i (v j*h i) + rowFee j (u i*l j))) = (∑ i, u i) • (h+l) := by
  simp only [sum_add_distrib,← rowFee_smul]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_smul,← smul_sum,rowFee_sum,e,smul_add]

variable {φ : V → ℝ}

def Across (β : Law V) (G : V → V → Prop) (J : Finset I) (P : ℝ) (φ : V → ℝ) :=
  ∀ i j : V, P < β.mass (G i) → β.mass (G j) < P → ∀ {a b : ℝ},
    0 < a → 0 < b → a*(β.mass (G i)-P) = b*(P-β.mass (G j)) →
      PaidBy β G J P φ (rowFee i a + rowFee j b)

theorem paidBy_cross (pair : Across β G J P φ) (h l : V → ℝ)
    (hs : ∀ i, h i = 0 ∨ (0 < h i ∧ P < β.mass (G i)))
    (ls : ∀ i, l i = 0 ∨ (0 < l i ∧ β.mass (G i) < P))
    (e : ∑ i, h i*(β.mass (G i)-P) = ∑ i, l i*(P-β.mass (G i))) :
    PaidBy β G J P φ (h+l) := by
  let u i := h i*(β.mass (G i)-P)
  let v i := l i*(P-β.mass (G i))
  have g : ∑ i, u i = ∑ i, v i := e
  have un (i) : 0 ≤ u i := by
    rcases hs i with z|⟨a,b⟩
    · simp [u,z]
    · exact (mul_pos a (sub_pos.mpr b)).le
  have vn (i) : 0 ≤ v i := by
    rcases ls i with z|⟨a,b⟩
    · simp [v,z]
    · exact (mul_pos a (sub_pos.mpr b)).le
  rcases lt_or_ge 0 (∑ i, u i) with t|t
  · have j (i j) : PaidBy β G J P φ (rowFee i (v j*h i) + rowFee j (u i*l j)) := by
      rcases hs i with z|⟨an,hi⟩
      · simpa [u,z,rowFee_zero] using paidBy_zero β G J P φ
      rcases ls j with z|⟨bn,hj⟩
      · simpa [v,z,rowFee_zero] using paidBy_zero β G J P φ
      exact pair i j hi hj
        (mul_pos (mul_pos bn (sub_pos.mpr hj)) an)
        (mul_pos (mul_pos an (sub_pos.mpr hi)) bn) (by unfold u v; ring)
    have y := paidBy_sum _ (fun i => paidBy_sum _ (j i))
    rw [cross_sum u v h l g] at y
    simpa [smul_smul,t.ne'] using paidBy_smul (inv_nonneg.mpr t.le) y
  have z : h+l = 0 := by
    ext i
    have a : h i = 0 := by
      rcases hs i with z|⟨hn,hi⟩
      · exact z
      have q : u i ≤ 0 := (single_le_sum (fun j _ => un j) (mem_univ i)).trans t
      exact (not_lt.mpr q (mul_pos hn (sub_pos.mpr hi))).elim
    have b : l i = 0 := by
      rcases ls i with z|⟨ln,li⟩
      · exact z
      have q : v i ≤ 0 := (single_le_sum (fun j _ => vn j) (mem_univ i)).trans (g.ge.trans t)
      exact (not_lt.mpr q (mul_pos ln (sub_pos.mpr li))).elim
    simp [a,b]
  rw [z]
  exact paidBy_zero _ _ _ _ _

theorem prepaid_cross (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (budget : StarBudget J.card P W) (h l : V → ℝ)
    (hs : ∀ i, h i = 0 ∨ (0 < h i ∧ P < β.mass (G i)))
    (ls : ∀ i, l i = 0 ∨ (0 < l i ∧ β.mass (G i) < P))
    (e : ∑ i, h i*(β.mass (G i)-P) = ∑ i, l i*(P-β.mass (G i))) :
    Prepaid β G J P W (h+l) := by
  exact paidBy_cross (φ:=fun _ => W)
    (fun i j hi hj {_ _} an bn t => prepaid_pair hd hp pl budget i j hi hj an bn t) h l hs ls e

end FormalResearch.Discrete.Paths.Fan
