import FormalResearch.Discrete.FanPremiumMass

/-!
# A common payout for all low rows

The split between high and low rows is intrinsic to the target.
Only the redraw rates and the resulting payout depend on the degree.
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


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


def highWeight (w : Law V) (b : V → ℝ) (P : ℝ) (v : V) :=
  if P ≤ b v then w.p v else 0
def lowWeight (w : Law V) (b : V → ℝ) (P : ℝ) (v : V) :=
  if b v < P then w.p v else 0

def highMass (w : Law V) (b : V → ℝ) (P : ℝ) := ∑ i, highWeight w b P i

def excessSum (h b : V → ℝ) (P : ℝ) := ∑ i, h i * (b i/P-1)
def rateSum (h b : V → ℝ) (d : ℕ) (P : ℝ) := ∑ i, h i * redrawRate d P (b i)
def lowMoment (l b : V → ℝ) (d : ℕ) (P : ℝ) := ∑ i, l i * (b i/P)^d

theorem weight_split (w : Law V) (b : V → ℝ) (P : ℝ) (v : V) :
    (highWeight w b P v = 0 ∨ (0 < highWeight w b P v ∧ P ≤ b v)) ∧
    (lowWeight w b P v = 0 ∨ (0 < lowWeight w b P v ∧ b v < P)) ∧
    highWeight w b P v + lowWeight w b P v = w.p v := by
  rcases le_or_gt P (b v) with e|e
  · simp only [highWeight,lowWeight,if_pos e,if_neg (not_lt.mpr e),add_zero]
    exact ⟨((w.nn v).eq_or_lt.imp Eq.symm fun x => ⟨x,e⟩),Or.inl trivial,trivial⟩
  · simp only [highWeight,lowWeight,if_neg (not_le.mpr e),if_pos e,zero_add]
    exact ⟨Or.inl trivial,((w.nn v).eq_or_lt.imp Eq.symm fun x => ⟨x,e⟩),trivial⟩

theorem weight_means (hp : 0 < P) (e : w.av b₀ = P) :
    let h := highWeight w b₀ P
    let l := lowWeight w b₀ P
    (∑ i, l i) = 1 - (∑ i, h i) ∧
      (∑ i, l i * (b₀ i/P)) = 1 - (∑ i, h i) - excessSum h b₀ P := by
  intro h l
  have t (i) : h i + l i = w.p i := (weight_split w b₀ P i).2.2
  have total : (∑ i, h i) + ∑ i, l i = 1 := by rw [← sum_add_distrib,sum_congr rfl
    (fun i _ => t i),Law.total]
  have z : (∑ i, h i*(b₀ i/P)) + ∑ i, l i*(b₀ i/P) = 1 := by
    rw [← sum_add_distrib]
    simp only [← add_mul,t]
    simp only [← mul_div_assoc,← sum_div]
    exact (div_eq_one_iff_eq hp.ne').mpr e
  unfold excessSum
  simp only [mul_sub,mul_one,sum_sub_distrib]
  constructor <;> linarith

theorem rate_totals (hp : 0 < P) (pl : P < 1) (d : ℕ)
    (cl : ∀ i, b₀ i ≤ 1) (g : ∀ i, h i = 0 ∨ (0 < h i ∧ P ≤ b₀ i)) :
    0 ≤ rateSum h b₀ d P ∧ rateSum h b₀ d P ≤ ∑ i, h i ∧
    excessSum h b₀ P ≤ (1-P)/P * ∑ i, h i ∧
    (rateSum h b₀ d P = d * excessSum h b₀ P ∨
      excessSum h b₀ P = (1-P)/P * rateSum h b₀ d P) := by
  have t (i) : 0 ≤ h i * redrawRate d P (b₀ i) ∧ h i * redrawRate d P (b₀ i) ≤ h i := by
    rcases g i with z|⟨u,v⟩
    · simp [z]
    · have r := redraw_rate hp pl v (cl i) d
      exact ⟨mul_nonneg u.le r.1,mul_le_of_le_one_right u.le r.2.1⟩
  refine ⟨sum_nonneg (fun i _ => (t i).1),sum_le_sum (fun i _ => (t i).2),?_,?_⟩
  · rw [mul_sum]
    apply sum_le_sum
    intro i _
    rcases g i with z|⟨u,_⟩
    · simp [z]
    rw [mul_comm _ (h i)]
    apply mul_le_mul_of_nonneg_left _ u.le
    rw [sub_div,div_self hp.ne']
    exact sub_le_sub_right (div_le_div_of_nonneg_right (cl i) hp.le) _
  have f : rateSum h b₀ d P = stepScale d P * excessSum h b₀ P := by
    unfold rateSum excessSum redrawRate
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [f]
  exact rate_cases d hp pl _
end FormalResearch.Discrete.Paths.Fan
