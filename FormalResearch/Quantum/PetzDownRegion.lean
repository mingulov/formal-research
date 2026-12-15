import FormalResearch.Quantum.PetzDown

/-!
# The complete attainable region for sandwiched α = 4, 5

The lower BSC/PSC and upper BEC conditions are jointly sufficient,
without any prior assumption on competitors. The same region is
realized with two fair bits and side dimensions three and two.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {m : ℕ} {r s H G : ℝ}


def DownBand (m : ℕ) (b i : ℝ → ℝ) (H G Z : ℝ) :=
  (0 ≤ H ∧ H ≤ log 2) ∧ (0 ≤ G ∧ G ≤ log 2) ∧
  Z ≤ bec m (exp ((1-(m:ℝ))*H)) (exp ((1-(m:ℝ))*G)) ∧
  (H+G ≤ log 2 → b (conv (i H) (i G)) ≤ Z) ∧
  (log 2 ≤ H+G → H+G-log 2+b (conv (i (log 2-H)) (i (log 2-G))) ≤ Z)

variable {Z : ℝ} {b i : ℝ → ℝ}

theorem band_duality : Band m b i H G (H+G-Z) ↔ DownBand m b i H G Z := by
  unfold Band DownBand floorH Upper
  constructor
  · rintro ⟨x,y,p,q,r⟩
    exact ⟨x,y,by linarith,fun a => by linarith [q a],fun a => by linarith [r a]⟩
  · rintro ⟨x,y,p,q,r⟩
    exact ⟨x,y,by linarith,fun a => by linarith [q a],fun a => by linarith [r a]⟩

theorem sandwiched_four_region :
    DownAchieved 4 H G Z ↔ DownBand 4 bin Lower.inv H G Z := by
  rw [attainable_duality (by decide : 0 < (4:ℕ)),petz_four_region,band_duality]

theorem sandwiched_four_small :
    DownSmall 4 H G Z ↔ DownBand 4 bin Lower.inv H G Z := by
  rw [small_duality (by decide : 0 < (4:ℕ)),petz_four_small,band_duality]

theorem sandwiched_four_compression : DownAchieved 4 H G Z ↔ DownSmall 4 H G Z :=
  sandwiched_four_region.trans sandwiched_four_small.symm

theorem sandwiched_five_region :
    DownAchieved 5 H G Z ↔ DownBand 5 Five.bin Five.inv H G Z := by
  rw [attainable_duality (by decide : 0 < (5:ℕ)),petz_five_region,band_duality]

theorem sandwiched_five_small :
    DownSmall 5 H G Z ↔ DownBand 5 Five.bin Five.inv H G Z := by
  rw [small_duality (by decide : 0 < (5:ℕ)),petz_five_small,band_duality]

theorem sandwiched_five_compression : DownAchieved 5 H G Z ↔ DownSmall 5 H G Z :=
  sandwiched_five_region.trans sandwiched_five_small.symm

end FormalResearch.Quantum.Renyi.Petz
