import FormalResearch.Quantum.LowerSixBlock
import FormalResearch.Quantum.SeventhBEC

/-!
# The order-seven price scale and its dual curve

The inverse of the strictly increasing cubic is chosen only on [1,64].
All later uses are accompanied by a proof of this range.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


def h (x : ℝ) := 1+21*x+35*x^2+7*x^3
def width (x : ℝ) := x*(1-x)

structure Pair (x y : ℝ) : Prop where
  x0 : 0 ≤ x
  x1 : x ≤ 1
  y0 : 0 ≤ y
  y1 : y ≤ 1
  eq : h x * h y = 64

variable {x y z t p q : ℝ}

theorem Pair.flip (s : Pair x y) : Pair y x :=
  ⟨s.y0,s.y1,s.x0,s.x1,(mul_comm _ _).trans s.eq⟩

theorem h_compare (a : 0 ≤ x) (b : 0 ≤ y) : h x ≤ h y ↔ x ≤ y := by
  have p : 0 < 21+35*x+35*y+7*x^2+7*x*y+7*y^2 := by positivity
  unfold h
  constructor <;> intro t
  · by_contra! h
    linarith [mul_pos (sub_pos.mpr h) p]
  · linarith [mul_nonneg (sub_nonneg.mpr t) p.le]

theorem h_low (a : 0 ≤ x) : 1 ≤ h x := by
  simpa [h] using (h_compare (le_refl 0) a).mpr a

theorem h_high (a : 0 ≤ x) (b : x ≤ 1) : h x ≤ 64 := by
  have e := (h_compare a (by norm_num : (0:ℝ) ≤ 1)).mpr b
  norm_num [h] at e
  exact e

theorem h_pos (a : 0 ≤ x) : 0 < h x := by linarith [h_low a]

theorem Pair.dual (s : Pair x y) : h y = 64 / h x :=
  (eq_div_iff (h_pos s.x0).ne').mpr ((mul_comm _ _).trans s.eq)

theorem Pair.antitone (s : Pair x y) (r : Pair z t) (xz : x ≤ z) : t ≤ y := by
  rw [← h_compare r.y0 s.y0,r.dual,s.dual]
  exact div_le_div_of_nonneg_left (by norm_num) (h_pos s.x0)
    ((h_compare s.x0 r.x0).mpr xz)

theorem exists_parameter (a : 1 ≤ p) (b : p ≤ 64) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, h x = p := by
  apply intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    (show ContinuousOn h (Set.Icc (0:ℝ) 1) by unfold h; fun_prop)
  norm_num [Set.mem_Icc,h]
  exact ⟨a,b⟩

def pick (p : ℝ) : ℝ :=
  if e : 1 ≤ p ∧ p ≤ 64 then Classical.choose (exists_parameter e.1 e.2) else 0

theorem pick_spec (a : 1 ≤ p) (b : p ≤ 64) :
    0 ≤ pick p ∧ pick p ≤ 1 ∧ h (pick p) = p := by
  rw [pick,dif_pos (show 1 ≤ p ∧ p ≤ 64 from ⟨a,b⟩)]
  obtain ⟨⟨u,v⟩,w⟩ := Classical.choose_spec (exists_parameter a b)
  exact ⟨u,v,w⟩

theorem pick_h (a : 0 ≤ x) (b : x ≤ 1) : pick (h x) = x := by
  obtain ⟨c,_,e⟩ := pick_spec (h_low a) (h_high a b)
  exact le_antisymm ((h_compare c a).mp e.le) ((h_compare a c).mp e.ge)

theorem dual_parameters (a : 1 ≤ p) (b : p ≤ 64) : Pair (pick p) (pick (64/p)) := by
  have hp : 0 < p := by linarith
  obtain ⟨c,d,e⟩ := pick_spec a b
  obtain ⟨f,g,j⟩ := pick_spec ((le_div_iff₀ hp).mpr (show 1*p ≤ 64 by linarith))
    ((div_le_iff₀ hp).mpr (by linarith))
  refine ⟨c,d,f,g,?_⟩
  rw [e,j,mul_div_cancel₀ _ hp.ne']


end FormalResearch.Quantum.Renyi.Lower.Seven
