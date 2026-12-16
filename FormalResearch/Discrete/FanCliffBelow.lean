import FormalResearch.Discrete.FanCliffSqueeze

/-!
# Every smaller exponent fails eventually
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t τ σ ρ ε s x y z c : ℝ} {o : Bool}
variable {bs ds : ℕ → ℕ} {X Y : ℕ → ℝ}

theorem cliff_low_window (l : Tendsto bs atTop atTop)
    (n : 2 ≤ a) (o : Bool) (p : 0 < c)
    (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c))
    (t : x < cliffExponent a c) :
    ∀ᶠ i in atTop, x < log (cliffValue a (bs i) (ds i) o)/log (bs i) := by
  have w := cliff_copies l p v
  have h := cliff_sizes a l w
  rcases lt_or_ge x 1 with j|j
  · refine cliff_under l (cliff_baseline a l w) ?_ j
    filter_upwards [h] with i k
    refine ⟨?_,cliff_ternary n k.1 k.2 o⟩
    have g := zero_lt_one.trans_le
      (gauge_index (show 1 ≤ gaugeLoad a (bs i) from le_max_left _ _)).1
    unfold gaugeFactor
    positivity
  obtain ⟨s,f,g⟩ := exists_between t
  obtain ⟨b,k⟩ := lt_min_iff.mp g
  have i := j.trans_lt f
  have u := (lt_max_iff.mp k).resolve_left (not_lt.mpr i.le)
  obtain ⟨P,Q,pp,qP,q,h1,h2,_,z⟩ := cliff_choice a p i
  let m : ℕ := 2^a-1
  have d : m+1=2^a := Nat.sub_add_cancel (one_le_pow₀ (by decide))
  let K := max 1 (ridgeLax m a (ridgeWidth a m P Q))
  have kp : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have qp := pp.trans qP
  have a' := cliff_floor a l v (by positivity : (0:ℝ) < (1/2)^a) pp qp kp
  rw [h1,h2,min_self,min_eq_right b.le] at a'
  refine cliff_under l a' ?_ f
  filter_upwards [h] with j l
  have b' := zero_lt_one.trans_le (gauge_index
    (show (1:ℝ) ≤ bs j by exact_mod_cast (show 1 ≤ bs j by omega))).1
  refine ⟨?_,cliff_below n l.1 l.2 o d pp qP q (z u)⟩
  unfold ridgeFloor
  positivity

end FormalResearch.Discrete.Paths.Fan
