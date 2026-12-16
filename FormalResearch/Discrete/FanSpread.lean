import FormalResearch.Discrete.FanAsymptotic

/-!
# The other obstruction: many distinct neighbors of one fork

For equality on biased bits an earlier hub forces all incident
later vertices to agree with it, as well as all of their parents.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {A : Pattern 2 I E}

def vicinity (A : Pattern 2 I E) (i : I) := (children A i).biUnion (parents A)
def same (z : Fin 2 → Bool) := z 1 = z 0

def hubCover (A : Pattern 2 I E) (i : I) (b : Bool) : Scope 2 I :=
  if b then sides ∅ (children A i) else sides (vicinity A i) ∅

def fixed (A : Pattern 2 I E) (i : I) (b : Bool) :=
  pin (hubCover A i b) (fun _ _ => b)

theorem hub_valid (A : Pattern 2 I E) (i : I) (z : Assignment 2 I Bool)
    (h : fits A same z) : fixed A i true z ∨ fixed A i false z := by
  have g (j : I) (hj : j ∈ children A i) : z 0 j = z 1 i := by
    obtain ⟨e,rfl,rfl⟩ := mem_row.mp ((child_iff _ _ _).mp hj)
    exact (h e).symm
  cases v : z 1 i
  · right
    intro j u hu
    fin_cases j
    · exact (notMem_empty _ hu).elim
    · obtain ⟨y,hy,q⟩ := mem_biUnion.mp hu
      obtain ⟨e,rfl,rfl⟩ := mem_row.mp q
      exact Eq.trans (h e) ((g _ hy).trans v)
  · left
    intro j u hu
    fin_cases j
    · exact (g _ hu).trans v
    · exact (notMem_empty _ hu).elim

theorem hub_prices (A : Pattern 2 I E) (i : I) (z : ∀ j, (parents A j).card ≤ k) :
    Paths.price (paths A) (hubCover A i true) ≤ k*(children A i).card ∧
    Paths.price (paths A) (hubCover A i false) ≤ (vicinity A i).card := by
  have e := sum_le_card_nsmul (children A i) (paths A 0) k (fun j _ => (later_price A _).trans_le (z j))
  have g := sum_le_card_nsmul (vicinity A i) (paths A 1) 1 (by
    intro j _
    rw [earlier_price]
    split <;> omega)
  simpa [Paths.price,Fin.sum_univ_two,hubCover,sides,nsmul_eq_mul,Nat.mul_comm] using And.intro e g

theorem hub_mass (A : Pattern 2 I E) (i : I) (p q : Law Bool) :
    (Paths.prior (sides p q)).mass (fixed A i true) = (q.p true)^(children A i).card ∧
    (Paths.prior (sides p q)).mass (fixed A i false) = (p.p false)^(vicinity A i).card := by
  simp [fixed,pin_mass,Fin.prod_univ_two,hubCover,sides]

theorem hub_price {p q : Law Bool} {C : ℝ} (h : Atomic A (sides p q) same C)
    (hp : 0 < Paths.density (sides p q) same)
    (z : ∀ j, (parents A j).card ≤ k) (i : I) :
    1 ≤ C * ((q.p true / Paths.density (sides p q) same ^ k) ^ (children A i).card +
      (p.p false / Paths.density (sides p q) same) ^ (vicinity A i).card) := by
  obtain ⟨μ,a,g⟩ := h
  have t := hp.le
  have u : Paths.density (sides p q) same ≤ 1 := Law.mass_one _ _
  rw [mul_add]
  refine (fit_cover μ (fixed A i true) (fixed A i false)
    (fun x hx => hub_valid A i x (a x hx))).trans (add_le_add ?_ ?_)
  · rw [div_pow,← pow_mul,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),mul_comm,← (hub_mass A i p q).1]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t u (hub_prices A i z).1)
      (μ.mass_nonneg _)).trans (g _ _)
  · rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),mul_comm,← (hub_mass A i p q).2]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one t u (hub_prices A i z).2)
      (μ.mass_nonneg _)).trans (g _ _)

def decay (k : ℕ) := 1/(1+(1/4:ℝ)^k)

theorem decay_spec (k : ℕ) : 1/2 ≤ decay k ∧ decay k < 1 := by
  unfold decay
  have g : (0:ℝ) < (1/4:ℝ)^k := by positivity
  have p := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (n:=k)
  rw [le_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem same_density {b : ℝ} (hb : 0 ≤ b) (he : b ≤ 1) :
    Paths.density (sides (coin (3/4) (by norm_num) (by norm_num)) (coin b hb he)) same =
      1/4+b/2 := by
  rw [← column_mean]
  simp [sides,column,Law.av,Law.mass,coin,same]
  ring

theorem hub_control {C : ℝ} (h : Universal A C) (z : ∀ j, (parents A j).card ≤ k) (i : I) :
    1 ≤ C * (2 * decay k ^ min (children A i).card (vicinity A i).card) := by
  let b := ((1/4:ℝ)^k)/2
  have n : 0 < b := by unfold b; positivity
  have m : b ≤ 1 := by
    have e : (1/4:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    unfold b
    linarith
  let p := coin (3/4) (by norm_num) (by norm_num)
  let q := coin b n.le m
  have eq : Paths.density (sides p q) same = 1/4+b/2 := same_density _ _
  have hp : 0 < Paths.density (sides p q) same := by rw [eq]; positivity
  have e := hub_price (h _ _ hp) hp z i
  rw [eq,show q.p true = b from rfl,show p.p false = 1/4 by norm_num [p,coin]] at e
  have a : b/(1/4+b/2)^k ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    exact le_trans (by unfold b; exact le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/4)
        (le_add_of_nonneg_right (by positivity)) k) (by norm_num : (0:ℝ) ≤ 1/2))
  have g : (1/4)/(1/4+b/2) = decay k := by unfold decay b; field_simp; ring
  rw [g] at e
  obtain ⟨l,u⟩ := decay_spec k
  have v : 0 ≤ decay k := by linarith
  rw [two_mul]
  exact e.trans (mul_le_mul_of_nonneg_left (add_le_add
    ((pow_le_pow_left₀ (by positivity) (a.trans l) _).trans
      (pow_le_pow_of_le_one v u.le (min_le_left _ _)))
    (pow_le_pow_of_le_one v u.le (min_le_right _ _))) (zero_le_one.trans (universal_ge h)))

end FormalResearch.Discrete.Paths.Fan
