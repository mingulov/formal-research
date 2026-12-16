import FormalResearch.Discrete.PackedTowerPrice

/-!
# A single necessary condition for heterogeneous degrees
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k a r b t l d : ℕ} (β : K ≃ₗ[Trice] Signal k)

include β in
theorem packet_cost {u : Kˣ} (a : orderOf u=b) (e : 3*l=b+1)
    {f : K → Trice} (p : Grade d f) :
    Grade (towerCost b d) (packet u b f) := by
  have q := packet_round a (by omega) p
  unfold towerCost
  split
  · next y =>
    have z : ∀ x, packet u b f x=0 := by
      rcases y with h|⟨h,n⟩
      · exact packet_linear_zero a e (grade_mono q h)
      have c := orbit_field_size β
      have k' : 0<k := by
        by_contra! t
        rw [show k=0 by omega,pow_zero] at c
        exact (Fintype.one_lt_card (α:=K)).ne c.symm
      exact polar_vanish (grade_mono q h) (packet_zero e _ _) (packet_step a _)
        (by rw [← c];exact FiniteField.pow_card _) a k' n
    exact fun x y => (z x).trans (z y).symm
  exact q

theorem tower_bound (e : 3*l=b+1) (v : b ∣ 3^r-1) (c : 1≤r) (j : r∣k)
    (f : K → Signal t) (d : Fin t → ℕ) (h : SideSafe β (3^a*l) f)
    (p : ∀ i, Grade (d i) (fun x => f x i)) :
    k≤a*r+∑ i, towerCost b (d i-2*a) :=
  tower_budget β e v c j f d _ h p (fun _ _ z _ q => packet_cost β z e q)

theorem tower_const (e : 3*l=b+1) (v : b ∣ 3^r-1) (c : 1≤r) (j : r∣k)
    (f : K → Signal t) (h : SideSafe β (3^a*l) f)
    (p : ∀ i, Grade d (fun x => f x i)) :
    k≤a*r+t*towerCost b (d-2*a) := by
  have u := tower_bound β e v c j f (fun _ => d) h p
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using u

end FormalResearch.Discrete.Tight.Packed
