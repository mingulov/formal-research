import FormalResearch.Discrete.StarSites

/-!
# Linear ID alphabets suffice for all local repeats

With M times the number of blocks many IDs, the exponential cost
of every repeated local pair can be made arbitrarily small.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {k r d e l m q : ℕ} {J C : Type}


variable [NeZero l] (J : Type) [Fintype J] [Nonempty J]

theorem local_price {M : ℕ} (hm : 0 < M) (hJ : M*l ≤ Fintype.card J) (r : ℕ) :
    (∑ a ∈ conflicts (localPairs l r), (uniform (Spot l r → J)).mass (repeatAt a)) ≤
      (((r:ℝ)*(6*r)) * (2*(6*r) + r*(6*r))) / M := by
  let E := localPairs l r
  let h := (Fintype.card J:ℝ)⁻¹
  let y := (r:ℝ)*(6*r)
  have size : (E.card:ℝ) ≤ (l:ℝ)*r*(6*r) := by exact_mod_cast local_count l r
  have pm : 0 < (M:ℝ) := by positivity
  have one : (1:ℝ) ≤ M := by exact_mod_cast hm
  have j : (M:ℝ)*l ≤ Fintype.card J := by exact_mod_cast hJ
  have yn : 0 ≤ y := by unfold y; positivity
  have a : (E.card:ℝ)*h ≤ y / M := by
    unfold h
    rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) pm]
    unfold y at *
    linarith only [mul_le_mul_of_nonneg_right size pm.le,
      mul_le_mul_of_nonneg_left j yn]
  have b : (E.card:ℝ)*h ≤ y := a.trans (div_le_self yn one)
  have u := conflict_price J E (6*r) local_degree local_loop
  push_cast at u
  refine u.trans ?_
  calc
    _ = (E.card:ℝ)*h * (2*(6*r:ℝ) + E.card*h) := by unfold h E; ring
    _ ≤ y/M * (2*(6*r:ℝ) + y) := mul_le_mul a (add_le_add le_rfl b)
      (by unfold h; positivity) (by positivity)
    _ = _ := by unfold y; ring

def faults (x : Spot l r → J) := (spoiled (localPairs l r) x).card

def weightBad (c : ℝ) (x : Spot l r → J) := if 0 < faults J x then c^(faults J x) else 0

theorem linear_tail (r : ℕ) {c δ : ℝ} (hc : 1 ≤ c) (hd : 0 < δ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (l : ℕ) [NeZero l] (J : Type) [Fintype J] [Nonempty J],
      M*l ≤ Fintype.card J →
      (uniform (Spot l r → J)).av (weightBad J c) ≤ δ := by
  let a := c^(8*(6*r)) * (((r:ℝ)*(6*r)) * (2*(6*r) + r*(6*r)))
  let z := min (1/2:ℝ) (δ/2)
  have hp : 0 < c := by linarith
  have zp : 0 < z := by unfold z; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (a/z)
  have mp : 0 < (M:ℝ) := lt_of_le_of_lt (by unfold a; positivity) hM
  have m : 0 < M := by exact_mod_cast mp
  refine ⟨M,m,?_⟩
  intro l _ J _ _ hJ
  have bound := mul_le_mul_of_nonneg_left (local_price J m hJ r)
    (show 0 ≤ c^(8*(6*r)) by positivity)
  have b : a/M ≤ z := (div_le_iff₀ mp).mpr (by
    rw [mul_comm]; exact ((div_lt_iff₀ zp).mp hM).le)
  rw [← mul_div_assoc] at bound
  have ok := bound.trans b
  refine (weighted_tail repeat_reads (conflicts (localPairs l r)) (faults J) (8*(6*r))
    (conflict_cover _ _ local_degree) hc (ok.trans (min_le_left _ _))).trans ?_
  linarith only [ok.trans (min_le_right _ _)]

end FormalResearch.Discrete.Tight.Star
