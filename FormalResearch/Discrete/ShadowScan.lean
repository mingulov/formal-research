import FormalResearch.Discrete.ShadowEntropy

/-!
# Uniform entropy losses over many scans

The starting pair need only be diagonal for the host-size obstruction.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {r m : ℕ} {V E : Type} [Fintype V] [Fintype E]

variable {w : E → Fin r → V} {z : ℝ}

theorem shadow_cost [Nonempty E] (hz : ∀ i, z ≤ shadowLoss w i) (hr : 2 ≤ r) (m : ℕ) {p : Law (E × E)}
    (hp : UniformCurrent p) (h : ∀ a, 0 < p.p a → Compatible w a.1 a.2) :
    0 < ∑ a, weight w m a ∧
    p.H + (m:ℝ)*r*(log (Fintype.card E) - (r-1:ℝ)*log (Fintype.card V) + z) -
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
  have hscan := (shadow_stable hz).cyclic (List.finRange r)
    (by simpa using hr) m hp hc
  rw [zero,zero_add,List.length_finRange] at hscan
  obtain ⟨pos,s⟩ := opening_cost m h
  change p.H + p.value f ≤ _ at s
  change _ ≤ p.value f at hscan
  exact ⟨pos,by linarith only [s,hscan]⟩

theorem diagonal_cost [Nonempty E] (hz : ∀ i, z ≤ shadowLoss w i) (hr : 2 ≤ r) (m : ℕ) :
    0 < ∑ a, weight w m a ∧
    log (Fintype.card E) + (m:ℝ)*r*(log (Fintype.card E) - (r-1:ℝ)*log (Fintype.card V) + z) -
      r*log (Fintype.card E) ≤ log (∑ a, weight w m a) := by
  let g : E → E × E := fun x => (x,x)
  let p := (uniform E).map g
  have hp : UniformCurrent p := by
    intro f
    rw [show p = (uniform E).map g from rfl,Law.av_map]
  have h (a) (ha : 0 < p.p a) : Compatible w a.1 a.2 := by
    obtain ⟨x,_,rfl⟩ := (uniform E).preimage_pos g _ ha
    exact fun _ => ⟨x,fun j => by simp [g]⟩
  obtain ⟨u,v⟩ := shadow_cost hz hr m hp h
  have e : p.H = log (Fintype.card E) := by
    rw [show p = (uniform E).map g from rfl,
      Law.H_map_injective _ _ (fun x y _ _ h => congrArg Prod.fst h),Law.H_uniform]
  rw [e] at v
  exact ⟨u,by linarith⟩

end FormalResearch.Discrete.Tight
