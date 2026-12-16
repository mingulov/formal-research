import FormalResearch.Discrete.FanGaugeLower

/-!
# Single-column samplers with separate hub and copy prices
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

def gaugeCut (a b : ℕ) (s : ℝ) := max ((1/2:ℝ)^a/s) ((1/2:ℝ)^b)

theorem gauge_price (v : 1 ≤ s) (g : a ≤ b) :
    0 < gaugeCut a b s ∧ gaugeCut a b s ≤ (1/2)^a ∧
      gaugeCut a b s ≤ (1/2)^a/s + (1/2)^b := by
  have l := zero_lt_one.trans_le v
  unfold gaugeCut
  exact ⟨by positivity,max_le (div_le_self (by positivity) v)
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) g),
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))⟩

theorem gauge_same (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    {v : V} (c : 1 ≤ x) (n : 1 ≤ s)
    (f : 1/2 ≤ x*brushCol R (p 1) v)
    (g : (1/2)^U.card ≤ s*(p 0).p v) (w : (1/2)^W.card ≤ (p 0).p v) :
    Spread A p R (x^(U.card+W.card+1)*s^J.card) := by
  rw [← Law.mass_single] at g w
  rw [pow_succ,pow_add]
  have t := spread_rectangle r (by norm_num) e c c c n (le_refl 1)
    (H:=fun z => z = v) (X:=fun z => R (sides z v)) (Z:=fun z => R (sides z v)) (S':=fun z => R (sides z v))
    f f f g (by rw [one_mul];exact w)
    (fun _ u => ⟨u,u⟩) (fun _ _ _ _ a b => b.symm ▸ a) (fun _ _ _ _ a b => b.symm ▸ a)
  simpa only [mul_one] using t

theorem gauge_high (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    {v : V} (n : 1 ≤ s) (f : 1/2 ≤ brushCol R (p 1) v)
    (g : gaugeCut U.card W.card s ≤ (p 0).p v) : Spread A p R (s^J.card) := by
  obtain ⟨a,b⟩ := max_le_iff.mp g
  rw [div_le_iff₀ (zero_lt_one.trans_le n),mul_comm] at a
  have t := gauge_same r e (le_refl 1) n (by rw [one_mul];exact f) a b
  simpa only [one_pow,one_mul] using t

theorem gauge_near (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    {v : V} (c : 1 ≤ C)
    (q : (1/2)^U.card ≤ (p 0).p v) (g : δ = 1/2-brushCol R (p 1) v)
    (n : 0 ≤ δ) (l : δ ≤ 3/8) (t : 24*W.card*δ ≤ 1+log C) :
    Spread A p R (exp 1*C) := by
  have f : (1/2:ℝ) ≤ exp (8*δ)*brushCol R (p 1) v := by
    apply spread_exp_cost (by linarith only [g,l])
    nlinarith only [g,n,l]
  have w : (1/2:ℝ)^W.card ≤ (1/2)^U.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) r.size
  apply spread_enlarge (gauge_same r e (spread_exp (by positivity))
    (le_refl 1) f (by rw [one_mul];exact q) (w.trans q))
  rw [one_pow,mul_one,← exp_nat_mul,← exp_log (zero_lt_one.trans_le c),← exp_add,exp_le_exp]
  push_cast
  have a : (U.card:ℝ) ≤ W.card := by exact_mod_cast r.size
  have b : (1:ℝ) ≤ W.card := by
    exact_mod_cast (show 1 ≤ W.card from card_pos.mpr ⟨i,(cluster_shared r).2⟩)
  linarith only [t,mul_le_mul_of_nonneg_right a n,mul_le_mul_of_nonneg_right b n]

end FormalResearch.Discrete.Paths.Fan
