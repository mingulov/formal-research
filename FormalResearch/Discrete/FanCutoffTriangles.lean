import FormalResearch.Discrete.FanCutoffBands

/-!
# Triangular windows and their exact total length
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u m c x y : ℕ} {F G : Finset (ℕ × ℕ)}

def cutLength (d r : ℕ) := (d-r+1)*(2*(d-r)+1)

def cutIntervals (n m d : ℕ) :=
  (range (d+1)).biUnion fun r => Ioc (n*(m+r)) (n*(m+r)+cutLength d r)

def cutSpectrum (n a : ℕ) :=
  (Ioc (n*n/2) (n*n)).filter fun e => ¬ cutBounded n e a

theorem cut_triangle (d r : ℕ) (v : 1 ≤ t) :
    8*t ≤ (4*d+3-4*r)^2 ↔ r ≤ d ∧ t ≤ cutLength d r := by
  rcases le_or_gt r d with p|p
  · have q : 4*d+3-4*r = 4*(d-r)+3 := by omega
    have b : (4*d+3-4*r)^2 = 8*cutLength d r+1 := by rw [q];unfold cutLength;ring
    omega
  rw [show 4*d+3-4*r=0 by omega]
  norm_num
  omega

theorem cut_length_bound (g : (4*d+3+1)^2 ≤ n) (r : ℕ) :
    1 ≤ cutLength d r ∧ cutLength d r < n := by
  have q := Nat.pow_le_pow_left (show 4*(d-r)+3 ≤ 4*d+3+1 by omega) 2
  have t : (4*(d-r)+3)^2 = 8*cutLength d r+1 := by unfold cutLength;ring
  have p : 0 < cutLength d r := by unfold cutLength;positivity
  omega

theorem cut_length_sum (d : ℕ) :
    6 * ∑ r ∈ range (d+1), cutLength d r = (d+1)*(d+2)*(4*d+3) := by
  induction d with
  | zero => simp [cutLength]
  | succ d h =>
    have z (r : ℕ) : cutLength (d+1) (r+1) = cutLength d r := by simp [cutLength]
    rw [sum_range_succ']
    simp only [z,mul_add 6,h]
    unfold cutLength
    rw [Nat.sub_zero]
    ring

theorem cut_intervals_count (m : ℕ) (g : (4*d+3+1)^2 ≤ n) :
    6*(cutIntervals n m d).card = (d+1)*(d+2)*(4*d+3) := by
  have b {i j : ℕ} (q : i < j) :
      n*(m+i)+cutLength d i < n*(m+j) := by
    have t := Nat.mul_le_mul_left n (show m+i+1 ≤ m+j by omega)
    rw [mul_add n (m+i),mul_one] at t
    exact lt_of_lt_of_le (Nat.add_lt_add_left (cut_length_bound g i).2 _) t
  have z : (↑(range (d+1)) : Set ℕ).PairwiseDisjoint
      (fun r => Ioc (n*(m+r)) (n*(m+r)+cutLength d r)) := by
    intro i _ j _ p
    rw [Function.onFun,disjoint_left]
    intro e u v
    obtain ⟨a,c⟩ := mem_Ioc.mp u
    obtain ⟨r,s⟩ := mem_Ioc.mp v
    rcases lt_or_gt_of_ne p with h|h
    · exact (b h).not_ge (r.le.trans c)
    exact (b h).not_ge (a.le.trans s)
  rw [cutIntervals,card_biUnion z]
  simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using cut_length_sum d

end FormalResearch.Discrete.Paths.Fan
