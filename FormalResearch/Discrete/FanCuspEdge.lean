import FormalResearch.Discrete.FanCuspOverlap

/-!
# Existence of a quantitatively cheap edge at the critical cap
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

theorem cusp_impossible (r : CuspBarrier R v q B w u τ δ T)
    (e : u*(m+1)=1) (n : Fintype.card V ≤ m+2) : False := by
  obtain ⟨d,_,l⟩ := cusp_unique r e n
  let z := min u (1-brushRow R q w + 2*δ)
  have b : ∀ x ∈ B, brushRow R q x ≤ z :=
    fun x f => le_min (r.bad x f).le (cusp_disjoint r d l x f)
  have a : v.av (brushRow R q) ≤ v.av (fun x =>
      brushRow R q w + (z-brushRow R q w)*(@ite ℝ (x ∈ B) (Classical.propDecidable _) 1 0)) := by
    apply v.av_le
    intro x
    by_cases f : x ∈ B
    · rw [if_pos f,mul_one]
      linarith only [b x f]
    rw [if_neg f,mul_zero,add_zero,cusp_last d x f]
  rw [r.row,Law.av_add,Law.av_const,Law.av_scale] at a
  change 1/2 ≤ brushRow R q w + (z-brushRow R q w)*tollMass v B at a
  have p := (cusp_error r).1
  have h := (cusp_slack r).2
  have o : 0 ≤ tollMass v B := Law.mass_nonneg _ _
  have j : tollMass v B ≤ 1 := Law.mass_one _ _
  have c : z ≤ 1/4 := (min_le_left _ _).trans r.cap
  have t : z ≤ 1-brushRow R q w + 2*δ := min_le_right _ _
  linarith only [a,h,mul_le_mul_of_nonneg_right t (sub_nonneg.mpr j),
    mul_le_mul_of_nonneg_right c (by linarith only [h,p] : 0 ≤ 2*tollMass v B-1),
    mul_nonneg p.le o]

theorem cusp_edge (size : Fintype.card V ≤ m+2) (e : u*(m+1)=1)
    (d : q.av (brushCol R v) = 1/2) (f : v.av (brushRow R q) = 1/2)
    (p : 0 < u) (l : u ≤ 1/4) (t : 0 < τ) (g : τ ≤ 1/4)
    (n : 0 < η) (j : 100*(((m+2:ℕ):ℝ)*η)=u^2*τ) :
    cuspEdge R v q (m+2) u τ η (η*τ) := by
  by_contra z
  obtain ⟨w,T,r⟩ := cusp_setup size (by positivity) d f p l t g n j z
  exact cusp_impossible r e size

end FormalResearch.Discrete.Paths.Fan
