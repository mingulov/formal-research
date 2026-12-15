import FormalResearch.Quantum.PetzDownRegion

/-!
# The conjectured band is attainable at every integer order m > 1

This is the constructive inclusion only. It does not claim that
arbitrary input states satisfy the two conjectured bounds outside
the orders and subclasses where necessity has been proved.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


open scoped Classical

def inverseOrdinary (m : ℕ) (H : ℝ) :=
  if h : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ ordinary m t = H then Classical.choose h else 0

theorem inverse_valid (hm : 1 < m) (a : 0 ≤ H) (b : H ≤ log 2) :
    0 ≤ inverseOrdinary m H ∧ inverseOrdinary m H ≤ 1/2 ∧
    ordinary m (inverseOrdinary m H) = H := by
  have g := crossover hm a b
  rw [inverseOrdinary,dif_pos g]
  exact Classical.choose_spec g

theorem ordinary_injective (hm : 1 < m) : Set.InjOn (ordinary m) (Set.Icc 0 (1/2)) := by
  intro x hx y hy e
  have g : (1:ℝ) < m := by exact_mod_cast hm
  have t := (div_left_inj' (show 1-(m:ℝ) ≠ 0 by linarith)).mp e
  exact (z_decreasing hm).injOn hx hy (Real.log_injOn_pos (z_pos hx.1 hx.2 m) (z_pos hy.1 hy.2 m) t)

theorem ordinary_inverse (hm : 1 < m) (a : 0 ≤ r) (b : r ≤ 1/2) :
    inverseOrdinary m (ordinary m r) = r := by
  have h : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/2 ∧ ordinary m t = ordinary m r := ⟨r,a,b,rfl⟩
  rw [inverseOrdinary,dif_pos h]
  obtain ⟨l,u,g⟩ := Classical.choose_spec h
  exact ordinary_injective hm ⟨l,u⟩ ⟨a,b⟩ g

theorem petz_inner_region {J : ℝ} (hm : 1 < m)
    (h : Band m (ordinary m) (inverseOrdinary m) H G J) : Small m H G J :=
  h.small hm rfl (inverse_valid hm)

theorem sandwiched_inner_region {Z : ℝ} (hm : 1 < m)
    (h : DownBand m (ordinary m) (inverseOrdinary m) H G Z) : DownSmall m H G Z :=
  (small_duality (by omega : 0 < m)).mpr (petz_inner_region hm (band_duality.mpr h))

end FormalResearch.Quantum.Renyi.Petz
