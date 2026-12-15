import FormalResearch.Discrete.TightCycle
import FormalResearch.Discrete.TightProduct
import FormalResearch.Discrete.TightRounding

/-!
# Tight cycles with arbitrary finite product laws

Lift a relation by separate deterministic relabellings in each part.
The induced law on all physical labels is the product of the pushforwards
since the underlying labels are distinct variables even at wrap-around.
Finally pass from a shared finite source to arbitrary real weights by
finite sums and products. No lower bound on any atom is needed.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset Filter Topology
open scoped Classical

variable {V W : Type} [Fintype W] [Fintype V] {r : ℕ}

def edgeProb (R : Finset (Fin r → V)) (p : Fin r → Law V) :=
  (block p).mass (fun x => x ∈ R)

def cycleProb (R : Finset (Fin r → V)) (m : ℕ) (p : Fin r → Law V) :=
  (block (fun _ : Fin (m+2) => block p)).mass (Windows R m)

theorem weighted_uniform [Nonempty V] (R : Finset (Fin r → V))
    (hr : 2 ≤ r) (m : ℕ) :
    edgeProb R (fun _ => uniform V) ^ reducedExponent r m ≤
      cycleProb R m (fun _ => uniform V) := by
  rw [edgeProb,cycleProb,block_uniform,block_uniform,mass_uniform,mass_uniform,
    Fintype.card_coe,Fintype.card_fun,Fintype.card_fun,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← pow_mul]
  exact tight_cycle _ hr _

def lifted (f : Fin r → W → V) (R : Finset (Fin r → V)) :=
  univ.filter (fun x => act f x ∈ R)

omit [Fintype V] in
theorem lifted_iff (f : Fin r → W → V) (R : Finset (Fin r → V)) (x : Fin r → W) :
    x ∈ lifted f R ↔ act f x ∈ R := by simp [lifted]

omit [Fintype V] [Fintype W] in
theorem act_mixed (f : Fin r → W → V) (x y : Fin r → W) (k : ℕ) :
    act f (mixedWord x y k) = mixedWord (act f x) (act f y) k := by
  funext j
  unfold act mixedWord
  split <;> rfl

omit [Fintype V] in
theorem lifted_cycle (f : Fin r → W → V) (R : Finset (Fin r → V)) (m : ℕ)
    (u : Fin (m+2) → Fin r → W) :
    Windows (lifted f R) m u ↔ Windows R m (act (fun _ => act f) u) := by
  simp only [Windows,lifted_iff,act_mixed]
  rfl

theorem weighted_image [Nonempty W] (f : Fin r → W → V) (R : Finset (Fin r → V))
    (hr : 2 ≤ r) (m : ℕ) :
    edgeProb R (fun i => (uniform W).map (f i)) ^ reducedExponent r m ≤
      cycleProb R m (fun i => (uniform W).map (f i)) := by
  have e := weighted_uniform (lifted f R) hr m
  rw [edgeProb,cycleProb] at e ⊢
  rw [block_map,block_map,Law.mass_map,Law.mass_map]
  rw [show Windows (lifted f R) m = _ from funext fun u => propext (lifted_cycle f R m u)] at e
  simp only [lifted_iff] at e
  exact e

/-- Each physical label in part j is sampled independently with law p j.
The relation and laws may be arbitrary; in particular zero mass is allowed. -/
theorem tight_product [Nonempty V] (R : Finset (Fin r → V)) (p : Fin r → Law V)
    (hr : 2 ≤ r) (m : ℕ) :
    edgeProb R p ^ (r*m+(r+3)*2^(r-2)) ≤ cycleProb R m p := by
  let z := Classical.arbitrary V
  let f (n : ℕ) (j : Fin r) := (p j).draw z n
  let a (n : ℕ) (j : Fin r) := (uniform (Fin (n+1))).map (f n j)
  have h : ∀ i, Converges (fun n => a n i) (p i) := fun i x => (p i).draw_limit z x
  have left : Tendsto (fun n => edgeProb R (a n)) atTop (𝓝 (edgeProb R p)) :=
    (Converges.block h).mass _
  have right : Tendsto (fun n => cycleProb R m (a n)) atTop (𝓝 (cycleProb R m p)) :=
    (Converges.block (fun _ => Converges.block h)).mass _
  exact le_of_tendsto_of_tendsto (left.pow (reducedExponent r m)) right
    (Eventually.of_forall fun n => weighted_image (f n) R hr m)

end FormalResearch.Discrete.Tight
