import FormalResearch.Discrete.FanCuspScales

/-!
# Sharp growth at the last alphabet with no fixed obstruction
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m M : ℕ} {X Y Z G T : V → Prop} {x y z u s t ε τ η ρ : ℝ}
variable {v q : Law V} {B : Finset V} {w : V}

/-- Every copy count is covered by the upper bound. The lower
comparison at the same scale needs only logarithmically many
copies (for each fixed a) and allows arbitrary joint laws. -/
theorem cusp_exact (r : ClusterRows A U W J i j) (v : 2 ≤ U.card)
    (p : 3 ≤ m) (a : m+1=2^U.card) (e : L=cuspLevel U.card W.card m) :
    SpreadAt A (m+2) (1/2) (cuspConstant U.card m * L^U.card) ∧
    ((2*(m:ℝ)+3)*U.card*log L ≤ J.card →
      ∀ C, FiniteAt A (m+2) (1/2) C → L^U.card ≤ (3*m+2)*C) := by
  obtain ⟨l,c,b,h⟩ := cusp_level p v r.size e
  constructor
  · have z := cusp_power _ a
    obtain ⟨τ,η,o,g,y,w,s,t,i,k,j',q⟩ := cusp_scales p l c z h
    intro V _ size p R f
    obtain ⟨b',d⟩ := brush_means p R
    have u : (1/2:ℝ)^U.card ≤ 1/4 := by
      have n := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) v
      norm_num at n
      exact n
    have H := cusp_edge size z (d.trans f) (b'.trans f) (by positivity) u o g y w
    exact cusp_sampler r f H o g l s t i k j' q
  intro d C F
  obtain ⟨p,_,f,h'⟩ := cusp_witness r p a l b d
  exact h' C (F (by simp [CuspLetter]) p _ f)

theorem cusp_canonical (v : 2 ≤ a) (w : a ≤ b) (q : 1 ≤ d)
    (m' : m=2^a-1) (e : L=cuspLevel a b m) :
    SpreadAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) (cuspConstant a m * L^a) ∧
    ((2*(m:ℝ)+3)*a*log L ≤ d →
      ∀ C, FiniteAt (clusterPattern d (a-1) (b-1)) (2^a+1) (1/2) C → L^a ≤ (3*m+2)*C) := by
  obtain ⟨t,x,y⟩ := cluster_sizes d (a-1) (b-1)
  rw [Nat.sub_add_cancel (show 1 ≤ a by omega)] at x
  rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at y
  have s : 4 ≤ 2^a := (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) v)
  have j := cusp_exact (L:=L) (m:=m) (cluster_shape q (Nat.sub_le_sub_right w 1))
    (by rw [x];exact v) (by omega) (by rw [x];omega) (by rw [x,y];exact e)
  rw [t,x,show m+2=2^a+1 by omega] at j
  exact j

end FormalResearch.Discrete.Paths.Fan
