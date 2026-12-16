import FormalResearch.Discrete.PackedBeamField

/-!
# Guaranteed multiplicity on every individual line
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K F : Type} [Field K] [Field F] [Algebra Trice F] [Algebra Trice K]
  [Fintype K] [Fintype F] [CharP F 3]

def beamOn (e : F →ₐ[Trice] K) (a b : K) (f : K → Trice) :=
  #{x : Fin 6 → K | Moments x ∧ Function.Injective x ∧ (∑ i, f (x i)=0) ∧
    ∀ i, ∃ t, x i=a*e t+b}

omit [CharP F 3] in
theorem beam_line_count {n : ℕ} (e : F →ₐ[Trice] K) {a b : K} (s : a≠0)
    (f : K → Trice) (h : BeamMany n (fun t => f (a*e t+b))) :
    21600≤beamOn e a b f * n := by
  obtain ⟨W,w⟩ := h
  let A := {x : Fin 6 → K // Moments x ∧ Function.Injective x ∧ (∑ i, f (x i)=0) ∧
    ∀ i, ∃ t, x i=a*e t+b}
  let x (u : BeamIndex) := (W u).1.val
  let y (u : BeamIndex) (j : Fin 6) := a*e (x u j)+b
  have m (u : BeamIndex) : Moments (y u) ∧ Function.Injective (y u) ∧
      (∑ j, f (y u j)=0) ∧ ∀ j, ∃ t, y u j=a*e t+b := by
    obtain ⟨p,i,r⟩ := (W u).1.property
    have v : Moments (fun j => e (x u j)) := by
      intro j t
      simp only [x,← map_pow,← map_sum,p j t,map_zero]
    exact ⟨six_shift (six_scale v _) _,fun _ _ z => i
      (e.injective (mul_left_cancel₀ s (add_right_cancel z))),r,fun j => ⟨x u j,rfl⟩⟩
  let C (u : BeamIndex) : A × Fin n := (⟨y u,m u⟩,(W u).2)
  have j : Function.Injective C := by
    intro u v z
    have t : y u=y v := congrArg (fun p : A × Fin n => p.1.val) z
    exact w (Prod.ext (Subtype.ext (funext fun k =>
      e.injective (mul_left_cancel₀ s (add_right_cancel (congrFun t k))))) (congrArg (fun p : A × Fin n => p.2) z))
  have r := Fintype.card_le_of_injective C j
  unfold BeamIndex A at r
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_perm,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_fin,Fintype.card_subtype] at r
  exact r

theorem beam_lines (e : F →ₐ[Trice] K) {a : K} (b : K) (s : a≠0) (f : K → Trice) :
    (Fintype.card F=81 → 4320≤beamOn e a b f) ∧
    (Fintype.card F=729 → 21600≤beamOn e a b f) := by
  constructor
  · intro q
    have t := beam_line_count e (b:=b) s f (beam_pivot q _)
    omega
  intro q
  have t := beam_line_count e (b:=b) s f (beam_arc q _)
  omega

end FormalResearch.Discrete.Tight.Packed
