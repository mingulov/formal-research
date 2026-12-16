import FormalResearch.Discrete.FanClusterMax

/-!
# Attaching the large row and bounding lost column mass
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
/-- Big-row choices depending only on the shared earlier value. -/
def clusterGood (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (P : ℝ) (b : ℕ) (y : V) := overlapCut (1/8) P b (brushCol R (p 1) y)

def clusterAttach (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (P : ℝ) (b : ℕ) (x y : V) := clusterGood p R P b y ∧ R (sides x y)

def clusterZone (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (P : ℝ) (b : ℕ) (x : V) := (1/64)*P^b ≤ (p 0).mass (clusterAttach p R P b x)

def clusterInside (R : (Fin 2 → V) → Prop) (Z : V → Prop) (x y : V) :=
  if Z x then brushMark R x y else 0

def clusterDegree (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (Z : V → Prop) (y : V) :=
  (p 1).av (fun x => clusterInside R Z x y)

def clusterDrop (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (P : ℝ) (b : ℕ) (y : V) :=
  if clusterGood p R P b y then
    brushCol R (p 1) y - clusterDegree p R (clusterZone p R P b) y else 0

variable {Z : V → Prop}

omit [Fintype V] in
theorem cluster_inside (R : (Fin 2 → V) → Prop) (Z : V → Prop) (x y : V) :
    0 ≤ clusterInside R Z x y ∧ clusterInside R Z x y ≤ 1 := by
  unfold clusterInside brushMark
  split_ifs <;> norm_num

theorem cluster_degree (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (Z : V → Prop) (y : V) :
    0 ≤ clusterDegree p R Z y ∧ clusterDegree p R Z y ≤ (p 1).mass Z ∧
    clusterDegree p R Z y ≤ brushCol R (p 1) y ∧
    brushCol R (p 1) y - clusterDegree p R Z y ≤ 1-(p 1).mass Z := by
  refine ⟨av_nn _ (fun _ => (cluster_inside _ _ _ _).1),?_,?_,?_⟩
  · apply Law.av_le
    intro x
    unfold clusterInside brushMark
    split_ifs <;> norm_num
  · apply Law.av_le
    intro x
    unfold clusterInside brushMark
    split_ifs <;> norm_num
  rw [brushCol,clusterDegree,Law.mass,← Law.av_sub]
  conv_rhs => lhs; rw [← (p 1).av_const 1]
  rw [← Law.av_sub]
  apply Law.av_le
  intro x
  unfold clusterInside brushMark
  split_ifs <;> norm_num

theorem cluster_drop_nn (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (P : ℝ) (b : ℕ) (y : V) : 0 ≤ clusterDrop p R P b y := by
  unfold clusterDrop
  split
  · exact sub_nonneg.mpr (cluster_degree _ _ _ _).2.2.1
  exact le_rfl

theorem cluster_drop (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (hp : 0 < P) (b : ℕ) :
    (p 0).av (clusterDrop p R P b) ≤ (1/64)*P^b := by
  let Z := clusterZone p R P b
  have e (y : V) : clusterDrop p R P b y = (p 1).av
      (fun x => if Z x then 0 else if clusterAttach p R P b x y then 1 else 0) := by
    unfold clusterDrop
    by_cases k : clusterGood p R P b y
    · rw [if_pos k,brushCol,clusterDegree,← Law.av_sub]
      apply Law.av_congr
      intro x _
      simp only [clusterAttach,k,true_and,clusterInside,brushMark,Z]
      split_ifs <;> norm_num
    simp [k,clusterAttach,Law.av_const]
  rw [funext e,Law.av_comm]
  apply Law.av_bound
  intro x
  by_cases u : Z x
  · simp only [u,↓reduceIte,Law.av_const]; positivity
  simp only [u,↓reduceIte]
  exact (lt_of_not_ge u).le

end FormalResearch.Discrete.Paths.Fan
