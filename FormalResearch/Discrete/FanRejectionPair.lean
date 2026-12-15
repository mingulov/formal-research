import FormalResearch.Discrete.FanRejectionChord

/-!
# Applying the rejection chord before decomposing the row prior

The two-row guarantees are compatible with one fixed linear
objective for all rows, not just a uniform guaranteed constant.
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


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


theorem rowFee_test (f : V → ℝ) (i : V) (x : ℝ) :
    ∑ v, rowFee i x v * f v = x * f i := by
  simp [rowFee,ite_mul]

theorem rejection_pair (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1) :
    Across β G J P (fun i => rejectScore J.card P (β.mass (G i))) := by
  intro i j hi hj a b an bn e
  have t := add_pos an bn
  let u := a/(a+b)
  have un : 0 ≤ u := (div_pos an t).le
  have ul : u ≤ 1 := (div_le_one t).mpr (by linarith)
  have k : (a+b)*u = a := mul_div_cancel₀ _ t.ne'
  have y : (a+b)*(1-u) = b := by linarith
  have g : u*β.mass (G i)+(1-u)*β.mass (G j) = P := by
    apply mul_left_cancel₀ t.ne'
    rw [mul_add,← mul_assoc,k,← mul_assoc,y]; linarith
  let f (z : V) := rejectScore J.card P (β.mass (G z))
  have v : RowBudget J.card P (u * f i + (1-u) * f j) u (β.mass (G j)) :=
    rejection_chord hd hp pl un ul (Law.mass_nonneg _ _) hj hi (Law.mass_one _ _) g
  have h := prepaid_offer (G:=G) i j (offer_pair_for hd hp pl v un ul hj hi g)
  have f' : (a+b) • (rowFee i u + rowFee j (1-u)) = rowFee i a + rowFee j b := by
    rw [smul_add,rowFee_smul,rowFee_smul,k,y]
  rw [← f']
  refine paidBy_smul t.le (paidBy_of_prepaid h ?_)
  simp only [Pi.add_apply,add_mul,sum_add_distrib,rowFee_total,rowFee_test]
  change u*f i+(1-u)*f j ≤ _
  ring_nf
  exact le_rfl

theorem rejection_prepaid (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (w : Law V) (e : w.av (fun i => β.mass (G i)) = P) :
    Prepaid β G J P (w.av (fun i => rejectScore J.card P (β.mass (G i)))) w.p := by
  apply paidBy_law
  refine paidBy_all (rejection_pair hd hp pl) ?_ w e
  intro i h a an
  have z : Prepaid β G J P 1 (rowFee i a) := prepaid_flat hp pl le_rfl i h an
  apply paidBy_of_prepaid z
  rw [rowFee_test,rowFee_total,h,rejectScore_flat J.card hp pl]
end FormalResearch.Discrete.Paths.Fan
