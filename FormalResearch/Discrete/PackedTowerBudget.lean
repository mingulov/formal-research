import FormalResearch.Discrete.PackedTowerJoin

/-!
# The general lifted orbit-packet obstruction
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k l a b t r : ℕ} (β : K ≃ₗ[Trice] Signal k)

theorem tower_budget (e : 3*l=b+1) (v : b ∣ 3^r-1) (c : 1≤r) (j : r∣k)
    (f : K → Signal t) (d D : Fin t → ℕ) (h : SideSafe β (3^a*l) f)
    (p : ∀ i, Grade (d i) (fun x => f x i))
    (q : ∀ i, ∀ u : Kˣ, orderOf u=b → ∀ z : K → Trice,
      Grade (d i-2*a) z → Grade (D i) (packet u b z)) :
    k ≤ a*r+∑ i, D i := by
  by_cases w : k≤a*r
  · exact w.trans (Nat.le_add_right _ _)
  have A : a≤k := (Nat.le_mul_of_pos_right a c).trans (by omega)
  obtain ⟨P,g,y,s⟩ := tower_descend β A f d p h
  let F := GaloisField 3 r
  let : Fintype F := Fintype.ofFinite _
  have m : Module.finrank Trice F=r := GaloisField.finrank 3 (by omega)
  have n : Module.finrank Trice K=k := by
    have u := FiniteField.pow_finrank_eq_card 3 K
    rw [orbit_field_size β] at u
    exact Nat.pow_right_injective (by decide : 2≤3) u
  obtain ⟨E⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F:=Trice) (K:=F) (L:=K)
    (by rw [m,n];exact j)
  let γ := (Module.finBasisOfFinrankEq Trice F m).equivFun
  have C : Fintype.card F=3^r := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 _ (by omega)
  obtain ⟨z,o⟩ := orbit_root (K:=F) (b:=b) (by rwa [C])
  let u := Units.map E.toMonoidHom z
  have L : orderOf u=b := (orderOf_injective _ (Units.map_injective E.injective) z).trans o
  refine joined_budget β (chart γ E P)
    (fun x i => packet u b (fun w => g w i) x) D (chart_grade γ E P)
    (fun i => q i u L _ (s i)) (by simp [chart]) (fun _ => packet_zero e _ _) ?_
  intro x hx w' t'
  exact y (ι:=Fin (b+1)) (by rw [Fintype.card_fin,e]) (orbitList u x b)
    (orbit_injective L e hx) (orbit_moments L e) (chart_kernel γ E P x w' b z) t'

end FormalResearch.Discrete.Tight.Packed
