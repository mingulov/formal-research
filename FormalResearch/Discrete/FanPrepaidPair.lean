import FormalResearch.Discrete.FanPrepaid

/-!
# Supported rays of the cone

A single stratum at density P or a balanced pair across P suffices.
The two types can be arbitrary letters, not necessarily distinct.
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


def rowFee (i : V) (a : ℝ) (v : V) := if v = i then a else 0

theorem rowFee_total (i : V) (a : ℝ) : ∑ v, rowFee i a v = a := by simp [rowFee]

omit [Fintype V] in
theorem rowFee_smul (v : V) (a b : ℝ) : a • rowFee v b = rowFee v (a*b) := by
  ext i
  by_cases z : i = v <;> simp [rowFee,z]

theorem prepaid_offer (i j : V) (h : Offers β (G j) (G i) J P W a) :
    Prepaid β G J P W (rowFee i a + rowFee j (1-a)) := by
  obtain ⟨A,L,μ,ν,an,ln,g,r,t,k⟩ := h
  let m (v : V) (x : I → V) := rowFee i A v * μ.p x + rowFee j L v * ν.p x
  have f (i v : V) {a : ℝ} (n : 0 ≤ a) : 0 ≤ rowFee i a v := by
    unfold rowFee
    split <;> simp [n]
  have z : ∑ v, (rowFee i a + rowFee j (1-a)) v = 1 := by
    simp only [Pi.add_apply,sum_add_distrib,rowFee_total]; ring
  refine ⟨m,fun v x => add_nonneg (mul_nonneg (f i v an) (μ.nn _))
    (mul_nonneg (f j v ln) (ν.nn _)),?_,?_,?_⟩
  · intro v x b
    by_cases p : 0 < rowFee i A v * μ.p x
    · have h := pos_of_mul_pos_left p (μ.nn _)
      have vi : v = i := by by_contra e; simp [rowFee,e] at h
      rw [vi]
      exact r x (by simpa [vi,rowFee] using h) (pos_of_mul_pos_right p (f i v an))
    have q : 0 < rowFee j L v * ν.p x := by unfold m at b; linarith
    have h := pos_of_mul_pos_left q (ν.nn _)
    have vj : v = j := by by_contra e; simp [rowFee,e] at h
    rw [vj]
    exact t x (by simpa [vj,rowFee] using h) (pos_of_mul_pos_right q (f j v ln))
  · rw [← sum_mul,z,one_mul]
    simpa only [m,mul_one,sum_add_distrib,← mul_sum,Law.total,rowFee_total] using g
  intro S hs x
  obtain ⟨l,r',e⟩ := k S hs x
  have y (v : V) : P^S.card * rawPin (m v) S x =
      rowFee i A v * leafCost P μ S x + rowFee j L v * leafCost P ν S x := by
    simp only [m,rawPin,add_mul,mul_assoc,sum_add_distrib,← mul_sum,leafCost,Law.mass,Law.av]
    ring
  constructor
  · rw [z,one_mul,mul_sum]
    simp only [y,sum_add_distrib,← sum_mul,rowFee_total]
    exact e
  intro v
  rw [pow_succ',mul_assoc,y,mul_add,Pi.add_apply,add_mul]
  apply add_le_add
  · by_cases vi : v = i
    · simpa [rowFee,vi,mul_assoc] using l
    · simp [rowFee,vi]
  · by_cases vj : v = j
    · simpa [rowFee,vj,mul_assoc] using r'
    · simp [rowFee,vj]

theorem prepaid_flat (hp : 0 < P) (pl : P < 1) (budget : W ≤ 1) (i : V)
    (e : β.mass (G i) = P) (an : 0 ≤ a) : Prepaid β G J P W (rowFee i a) := by
  have h := prepaid_offer (G:=G) i i (offer_high hp pl.le le_rfl e.ge budget (G i) J)
  have f : a • (rowFee i 1 + rowFee i (1-1)) = rowFee i a := by
    ext v
    by_cases u : v = i <;> simp [rowFee,u]
  exact f ▸ prepaid_smul an h

theorem prepaid_pair (hd : 2 ≤ J.card) (hp : 0 < P) (pl : P < 1)
    (budget : StarBudget J.card P W) (i j : V) (hi : P < β.mass (G i)) (hj : β.mass (G j) < P)
    (an : 0 < a) (bn : 0 < b)
    (e : a*(β.mass (G i)-P) = b*(P-β.mass (G j))) :
    Prepaid β G J P W (rowFee i a + rowFee j b) := by
  have t := add_pos an bn
  let u := a/(a+b)
  have un : 0 ≤ u := (div_pos an t).le
  have ul : u ≤ 1 := (div_le_one t).mpr (by linarith)
  have k : (a+b)*u = a := mul_div_cancel₀ _ t.ne'
  have y : (a+b)*(1-u) = b := by linarith
  have g : u*β.mass (G i)+(1-u)*β.mass (G j) = P := by
    apply mul_left_cancel₀ t.ne'
    rw [mul_add,← mul_assoc,k,← mul_assoc,y]; linarith
  have h := prepaid_offer (G:=G) i j (offer_pair hd hp pl budget un ul hj hi g)
  have f : (a+b) • (rowFee i u + rowFee j (1-u)) = rowFee i a + rowFee j b := by
    rw [smul_add,rowFee_smul,rowFee_smul,k,y]
  rw [← f]
  exact prepaid_smul t.le h
end FormalResearch.Discrete.Paths.Fan
