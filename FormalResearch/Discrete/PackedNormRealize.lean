import FormalResearch.Discrete.PackedNormFixed

/-!
# Every nonzero norm sum is realized on a distinct orbit list
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Fintype K] {s l b : ℕ}
  (c : Fintype.card K=3^(2*s))

include c in
theorem norm_nonzero_lift (y : normFixed K s) (a : y≠0) :
    ∃ z : K, z≠0 ∧ z^(3^s+1)=(y:K) := by
  have v := norm_product_size c
  have w : (y:K) ≠ 0 := fun e => a (Subtype.ext e)
  apply orbit_lift v w
  have h : 0<(3:ℕ)^s := by positivity
  have t : (y:K)^(3^s)=(y:K) := y.property
  apply mul_right_cancel₀ w
  rw [one_mul,← pow_succ,Nat.sub_add_cancel h,t]

theorem norm_orbit_sum {u : Kˣ} (o : orderOf u=b) (e : 3*l=b+1) (h : 2*b=3^s+1)
    {z : K} (p : z≠0) :
    (∑ i, normAtom c (orbitList u z b i) : normFixed K s) = -normAtom c z := by
  apply Subtype.ext
  rw [norm_total]
  have d := tally_twice _ (orbit_moments (z:=z) o e) (orbit_injective o e p)
    ((Fintype.card_fin _).trans e.symm) (by omega)
  rw [show 3*l-1=b by omega,orbit_last o e,neg_sq,← pow_mul,mul_comm b 2,h] at d
  exact d

theorem norm_realize (h : 2*(3*l-1)=3^s+1) (y : normFixed K s) (a : y≠0) :
    ∃ x : Fin (3*l) → K, Function.Injective x ∧ Moments x ∧ ∑ i, normAtom c (x i)=y := by
  let b := 3*l-1
  have hl : 1≤l := by
    by_contra! n
    rw [show l=0 by omega] at h
    simp at h
  have e : 3*l=b+1 := by unfold b;omega
  have d : b ∣ Fintype.card K-1 := by
    rw [norm_product_size c,← h]
    exact (dvd_mul_left _ _).mul_right _
  obtain ⟨u,o⟩ := orbit_root d
  obtain ⟨z,w,t⟩ := norm_nonzero_lift c (-y) (neg_ne_zero.mpr a)
  rw [e]
  refine ⟨_,orbit_injective o e w,orbit_moments o e,?_⟩
  rw [norm_orbit_sum c o e h w,show normAtom c z= -y from Subtype.ext t,neg_neg]

end FormalResearch.Discrete.Tight.Packed
