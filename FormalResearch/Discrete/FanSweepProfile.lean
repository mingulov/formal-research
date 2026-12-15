import FormalResearch.Discrete.FanSweepCombine

/-!
# The complete relative excess profile

This is an equivalence for B-1 itself, including when this
quantity is smaller than any inverse power of the alphabet.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N : ℕ → ℝ} {E : ℕ → ℕ} {x a b : ℝ}
variable {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)] {D K : ℕ → ℕ}

def sweepModel (n : ℝ) (d k : ℕ) :=
  let e := sliceStart d k
  coneModel (n-1) d k * sweepUnit n e / sweepCost n e

theorem sweep_model_pos {n : ℝ} {d k : ℕ} (v : 2 ≤ n) (hd : 2 ≤ d) (hk : d < k) :
    0 < sweepModel n d k := by
  have p := cone_pos (by linarith : 0 < n-1) (show 0 < d by omega) hk
  obtain ⟨a,b⟩ := (sweep_pos v (show 0 < sliceStart d k by exact Nat.succ_pos _)).2.2
  exact div_pos (mul_pos p a) b

theorem sweep_profile
    (l : Tendsto (fun i => (Fintype.card (V i):ℝ)) atTop atTop)
    (t : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i) :
    Tendsto (fun i => (conePeak (V i) (D i) (K i) - 1) /
      sweepModel (Fintype.card (V i)) (D i) (K i)) atTop (𝓝 1) := by
  have g := sweep_normalized (V:=V) (D:=D) (K:=K) (E:=fun i => sliceStart (D i) (K i)) l
    (t.mono fun i v => ⟨v.1,v.2,slice_grid (by omega) v.2,by exact Nat.succ_pos _⟩)
  have h := (cone_profile V l t).mul g
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [t] with i v
  have r : 0 < conePeak (V i) (D i) (K i) :=
    zero_lt_one.trans_le ((le_max_left _ _).trans (cone_finite (V i) v.1 v.2).1)
  simp only [sweepModel,sweepRatio,sweepPrice,div_eq_mul_inv,mul_inv_rev,inv_inv]
  rw [show 1-(conePeak (V i) (D i) (K i))⁻¹ =
    (conePeak (V i) (D i) (K i)-1)*(conePeak (V i) (D i) (K i))⁻¹ by
      rw [sub_mul,mul_inv_cancel₀ r.ne',one_mul]]
  generalize coneModel _ _ _ = a
  generalize sweepCost _ _ = b
  generalize sweepUnit _ _ = c
  field_simp

end FormalResearch.Discrete.Paths.Fan
