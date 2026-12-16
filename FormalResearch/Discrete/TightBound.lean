import FormalResearch.Discrete.TightCube
import FormalResearch.Discrete.TightCount

/-!
# Entropy lower bound for all labelled tight cycles

Combine the closing coupling and the scan estimate, then eliminate
the logarithms. The rate per interior step is log q − (r−1) log n,
not log(q/n^r): the free label matters. The entropy cost of the
coupling is charged at the two ends only, independent of the length.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V : Type} [Fintype E] [Fintype V] {r : ℕ} {w : E → Fin r → V}

omit [Fintype E] [Fintype V] in
theorem Compatible.link {x y : E} (h : Compatible w x y) : Link w x y := by
  intro k _
  obtain ⟨z,hz⟩ := h (fun j => decide (j.val < k))
  exact ⟨z,funext fun j => by simpa [mixedWord] using hz j⟩

omit [Fintype E] [Fintype V] in
theorem Compatible.rev {x y : E} (h : Compatible w x y) : Link w y x := by
  intro k _
  obtain ⟨z,hz⟩ := h (fun j => decide (¬ j.val < k))
  refine ⟨z,funext fun j => ?_⟩
  by_cases e : j.val < k <;> simp [mixedWord,hz,e]

omit [Fintype V] in
theorem opening_cost (m : ℕ) {p : Law (E × E)}
    (h : ∀ a, 0 < p.p a → Compatible w a.1 a.2) :
    0 < ∑ a, weight w m a ∧
    p.H + p.value (transfer (key w) (rounds (List.finRange r) m) (closing w)) ≤
      log (∑ a, weight w m a) := by
  let f := transfer (key w) (rounds (List.finRange r) m) (closing w)
  have hc : p.Supports (closing w) := by
    refine ⟨fun a => by unfold closing; split <;> simp,?_⟩
    exact fun a ha => by simp [closing,(h a ha).rev]
  have sf : p.Supports f := transfer_support _ _ hc
  have hw : p.Supports (weight w m) := by
    refine ⟨?_,?_⟩
    · intro a
      unfold weight
      split
      · exact sf.1 a
      · exact le_rfl
    intro a ha
    rw [weight,if_pos (h a ha).link]
    exact sf.2 a ha
  have eq : p.value (weight w m) = p.value f := by
    apply p.av_congr
    intro a ha
    rw [weight,if_pos (h a ha).link]
  obtain ⟨pos,s⟩ := p.log_sum (weight w m) hw
  change p.H + p.value (weight w m) ≤ _ at s
  rw [eq] at s
  exact ⟨pos,s⟩

theorem cycle_cost [Nonempty E] (hr : 2 ≤ r) (m : ℕ) {p : Law (E × E)}
    (hp : UniformCurrent p) (h : ∀ a, 0 < p.p a → Compatible w a.1 a.2) :
    0 < ∑ a, weight w m a ∧
    p.H + (m:ℝ)*r*(log (Fintype.card E) - (r-1:ℝ)*log (Fintype.card V)) -
      r*(2*log (Fintype.card E)-p.H) ≤ log (∑ a, weight w m a) := by
  let f := transfer (key w) (rounds (List.finRange r) m) (closing w)
  have hc : p.Supports (closing w) := by
    refine ⟨fun a => by unfold closing; split <;> simp,?_⟩
    exact fun a ha => by simp [closing,(h a ha).rev]
  have zero : p.value (closing w) = 0 := by
    refine Eq.trans ?_ (p.av_const 0)
    apply p.av_congr
    intro a ha
    simp [closing,(h a ha).rev]
  have hscan := (stable_relation w).cyclic (List.finRange r)
    (by simpa using hr) m hp hc
  rw [zero,zero_add,List.length_finRange] at hscan
  obtain ⟨pos,s⟩ := opening_cost m h
  change p.H + p.value f ≤ _ at s
  change _ ≤ p.value f at hscan
  exact ⟨pos,by linarith only [s,hscan]⟩

def exponent (r m : ℕ) := r*(m+2) + (r+1)*2^r - 4*r

theorem excess_nonneg {r : ℕ} (hr : 2 ≤ r) : 4*r ≤ (r+1)*2^r := by
  have h : 4 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  nlinarith

theorem exponent_pos (hr : 2 ≤ r) (m : ℕ) : 0 < exponent r m := by
  unfold exponent
  have := excess_nonneg hr
  have : 0 < r*(m+2) := by positivity
  omega

theorem exponent_cast (hr : 2 ≤ r) (m : ℕ) :
    (exponent r m : ℝ) = r*(m+2:ℝ) + (r+1:ℝ)*2^r - 4*r := by
  have h : 4*r ≤ r*(m+2) + (r+1)*2^r := (excess_nonneg hr).trans (Nat.le_add_left _ _)
  rw [exponent,Nat.cast_sub h]
  push_cast
  rfl

theorem indexed_bound [Nonempty E] [Nonempty V] (hw : Function.Injective w)
    (hr : 2 ≤ r) (m : ℕ) :
    ((Fintype.card E:ℝ) / (Fintype.card V:ℝ)^r) ^ exponent r m ≤
      (Fintype.card {u : Fin (m+2) → E // ringOK (Link w) m u} : ℝ) /
        (Fintype.card V:ℝ)^(r*(m+2)) := by
  obtain ⟨p,hp,h,c⟩ := cube hw
  obtain ⟨pos,s⟩ := cycle_cost hr m hp h
  rw [← count hw]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_div pos.ne' (by positivity),Real.log_pow,exponent_cast hr]
  push_cast
  have h := mul_le_mul_of_nonneg_left c (show 0 ≤ (r:ℝ)+1 by positivity)
  linarith only [h,s]

end FormalResearch.Discrete.Tight
