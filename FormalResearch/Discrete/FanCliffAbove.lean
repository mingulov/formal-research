import FormalResearch.Discrete.FanCliffBelow

/-!
# The exact transition on the logarithmic copy scale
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

theorem cliff_high_window (l : Tendsto bs atTop atTop)
    (n : 2 ≤ a) (o : Bool) (p : 0 < c)
    (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c))
    (t : cliffExponent a c < x) :
    ∀ᶠ i in atTop, log (cliffValue a (bs i) (ds i) o)/log (bs i) < x := by
  have h := cliff_sizes a l (cliff_copies l p v)
  rcases min_lt_iff.mp t with j|j
  · let K := max 1 (cuspConstant a (2^a-1))
    have k : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
    refine cliff_over l (cliff_ceiling a l k) ?_ j
    filter_upwards [h] with i q
    exact ⟨cliff_positive n q.1 q.2 o,cliff_saturated n q.1 q.2 o⟩
  obtain ⟨s,f,g⟩ := exists_between j
  obtain ⟨b,k⟩ := max_lt_iff.mp f
  obtain ⟨P,Q,pp,qP,q,h1,h2,z,_⟩ := cliff_choice a p b
  let m : ℕ := 2^a-1
  have d : m+1=2^a := Nat.sub_add_cancel (one_le_pow₀ (by decide))
  let K := max 1 (ridgeConstant a (ridgeSlack m P Q))
  have kp : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have a' := cliff_rate l v (by positivity : (0:ℝ) < (1/2)^a) pp (pp.trans qP) kp
  rw [h1,h2,max_self] at a'
  refine cliff_over l a' ?_ g
  filter_upwards [h] with i w
  exact ⟨cliff_positive n w.1 w.2 o,cliff_above n w.1 w.2 o d pp qP q (z k)⟩

/-- The exact logarithmic exponent. The flag is false for all
joint laws and true for product laws only; the same answer
holds for both, with no regularity assumption on the widths. -/
theorem cliff_exponent (l : Tendsto bs atTop atTop)
    (n : 2 ≤ a) (o : Bool) (p : 0 < c)
    (v : Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 c)) :
    Tendsto (fun i => log (cliffValue a (bs i) (ds i) o)/log (bs i))
      atTop (𝓝 (cliffExponent a c)) :=
  tendsto_order.mpr ⟨fun _ => cliff_low_window l n o p v,
    fun _ => cliff_high_window l n o p v⟩

end FormalResearch.Discrete.Paths.Fan
