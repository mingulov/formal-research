import FormalResearch.Discrete.FanCommonScore

/-!
# Multiplying bounds without changing the binary instance

Use the average logarithm under a single law. The least joint
product, not the product of separate minima, is the relevant quantity.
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


theorem average_log_bound (w : Law V) {f : V → ℝ} (h : ∀ i, 0 < f i) :
    w.av (fun i => log (f i)) ≤ log (w.av f) := by
  have n := av_all_pos w h
  have z : w.av (fun i => log (f i)-log (w.av f)) ≤
      w.av (fun i => (w.av f)⁻¹ * f i-1) := by
    apply Law.av_le
    intro i
    rw [← Real.log_div (h i).ne' n.ne',inv_mul_eq_div]
    exact Real.log_le_sub_one_of_pos (div_pos (h i) n)
  rw [Law.av_sub,Law.av_const,Law.av_sub,Law.av_scale,Law.av_const,
    inv_mul_cancel₀ n.ne',sub_self,sub_nonpos] at z
  exact z

omit [Fintype I] [DecidableEq I] in
theorem common_product (w : Law V) (S : Finset I) (f : I → V → ℝ)
    (n : ∀ i v, 0 < f i v) (wp : 0 < W) (h : ∀ v, W ≤ ∏ i ∈ S, f i v) :
    W ≤ ∏ i ∈ S, w.av (f i) := by
  have l := fun i => av_all_pos w (n i)
  apply (Real.log_le_log_iff wp (prod_pos (fun i _ => l i))).mp
  rw [Real.log_prod (fun i _ => (l i).ne')]
  refine le_trans ?_ (sum_le_sum (fun i _ => average_log_bound w (n i)))
  simp only [Law.av]
  rw [sum_comm]
  simp only [← mul_sum]
  change log W ≤ w.av (fun v => ∑ i ∈ S, log (f i v))
  conv_lhs => rw [← w.av_const (log W)]
  apply Law.av_le
  intro v
  rw [← Real.log_prod (fun i _ => (n i v).ne')]
  exact Real.log_le_log wp (h v)

def forestValue (D : Pattern 2 I E) (P q : ℝ) :=
  ∏ i, orValue (children D i).card P q

theorem forest_floor (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (wp : 0 < W) (h : ∀ q ∈ Set.Icc (0:ℝ) 1, W ≤ forestValue D P q) :
    W ≤ ∏ i, rowFloor p R P (children D i).card := by
  simp only [floor_rejected pl e]
  apply common_product (rejected pl e) univ
    (fun i v => orValue (children D i).card P (rowPoint p R P v)) _ wp
  · exact fun v => h _ (rowPoint_mem _ _ hp _)
  · intro i v
    have g := rowPoint_mem p R hp v
    exact orValue_pos _ hp pl g.1 g.2
end FormalResearch.Discrete.Paths.Fan
