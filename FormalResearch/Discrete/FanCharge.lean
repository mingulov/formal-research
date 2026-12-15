import FormalResearch.Discrete.FanPacking

/-!
# A lower bound from any packing

The center price is one. An upper bound d on each tip price
can be used even if distinct motifs are connected by extra edges.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E}

theorem choices (a b : ℝ) (t : ℕ) :
    (∑ f : Fin t → Bool, a^(chosen f true).card * b^(chosen f false).card) = (a+b)^t := by
  let g (i : Bool) := if i then a else b
  have e : (∑ f : Fin t → Bool, ∏ j, g (f j)) = (a+b)^t := by
    simpa [Fintype.sum_bool,g] using (Fintype.prod_sum (fun (_ : Fin t) i => g i)).symm
  rw [← e]
  apply sum_congr rfl
  intro f _
  rw [← prod_filter_mul_prod_filter_not univ (fun j => f j = true)]
  have h : univ.filter (fun j => ¬f j = true) = chosen f false := by
    ext j
    simp [chosen]
  rw [h,← prod_const,← prod_const]
  exact congrArg₂ (· * ·) (prod_congr rfl fun j hj => by simp [g,(mem_filter.mp hj).2])
    (prod_congr rfl fun j hj => by simp [g,(mem_filter.mp hj).2])

theorem charge_term {m C a b P : ℝ} (pos : 0 < P) (r s d : ℕ)
    (h : P^(r + d*(s*2))*m ≤ C * (a^r*b^(s*2))) :
    m ≤ C * ((a/P)^r * ((b/P^d)^2)^s) := by
  rw [← pow_mul,Nat.mul_comm 2 s,div_pow,div_pow,← pow_mul,div_mul_div_comm,
    ← pow_add,← mul_div_assoc,le_div_iff₀ (pow_pos pos _),mul_comm]
  exact h

theorem charge_packing (w : Packing A t d) {p q : Law Bool} {C : ℝ}
    (hp : 0 < density p q relation) (h : Atomic A (sides p q) binary C) :
    1 ≤ C * (p.p true/density p q relation + (q.p true/(density p q relation)^d)^2)^t := by
  obtain ⟨ν,support,caps⟩ := h
  refine (packing_cover w ν support).trans ?_
  rw [← choices,mul_sum]
  apply sum_le_sum
  intro f _
  have g := caps (sides (roots w f) (tips w f)) (fun _ _ => true)
  rw [side_density,marked_mass] at g
  have h := (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hp.le (density_le _ _ _) (test_price w f))
    (ν.mass_nonneg _)).trans g
  rw [roots_size,tips_size] at h
  exact charge_term hp _ _ d h

def rareCenter := coin (15/31) (by norm_num) (by norm_num)
def rareTip := coin (1/32) (by norm_num) (by norm_num)

theorem half_density : Paths.density (sides rareCenter rareTip) binary = 1/2 := by
  rw [side_density,rareCenter,rareTip,coin_density]
  norm_num

theorem packed_cost (w : Packing A t 2) {C : ℝ} (h : Atomic A (sides rareCenter rareTip) binary C) :
    ((1984:ℝ)/1951)^t ≤ C := by
  have g : density rareCenter rareTip relation = 1/2 := (side_density _ _).symm.trans half_density
  have q := charge_packing w (by rw [g]; norm_num) h
  rw [g,show rareCenter.p true = 15/31 from rfl,show rareTip.p true = 1/32 from rfl,
    show (15/31)/((1:ℝ)/2)+((1/32)/(1/2)^2)^2 = (1984/1951:ℝ)⁻¹ by norm_num,
    inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),one_mul] at q
  exact q

theorem fork_failure (w : Packing A 1 d) :
    ∃ p q : Law Bool, Paths.density (sides p q) binary = 1/2 ∧ ¬ Atomic A (sides p q) binary 1 := by
  let v : ℝ := ((1:ℝ)/2)^d
  let b := v^2/2
  have v₀ : 0 < v := by unfold v; positivity
  have v₁ : v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have b₀ : 0 < b := by unfold b; positivity
  have b₁ : b ≤ 1/2 := div_le_div_of_nonneg_right
    (pow_le_one₀ v₀.le v₁) (by norm_num)
  let a := (1/2-b)/(1-b)
  have m : 0 < 1-b := by linarith
  have e : a*(1-b) = 1/2-b := div_mul_cancel₀ _ m.ne'
  have a₀ : 0 ≤ a := div_nonneg (sub_nonneg.mpr b₁) m.le
  have a₁ : a ≤ 1 := (div_le_iff₀ m).mpr (by linarith)
  let p := coin a a₀ a₁
  let q := coin b b₀.le (by linarith)
  have g : density p q relation = 1/2 := by
    rw [coin_density]
    linarith only [e]
  refine ⟨p,q,(side_density _ _).trans g,fun h => ?_⟩
  have k := charge_packing w (by rw [g]; norm_num) h
  rw [g,show p.p true = a from rfl,show q.p true = b from rfl,pow_one,one_mul,
    show (b/v)^2 = b/2 by unfold b; field_simp] at k
  have aa : a ≤ (1-b)/2 := (div_le_iff₀ m).mpr (by nlinarith [sq_nonneg b])
  linarith

end FormalResearch.Discrete.Paths.Fan
