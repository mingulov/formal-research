import FormalResearch.Discrete.PackedTraceAttain

/-!
# Independence of the powers of Frobenius
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] {k : ℕ}

def polyAdd (c : Fin k → K) (x : K) := ∑ i, c i * x^(3^i.val)

theorem norm_basis_bound (i : Fin k) : 3^i.val < 3^k-1 := by
  have a := Nat.pow_le_pow_right (by decide : 0<3) i.isLt
  rw [pow_succ] at a
  have b : (0:ℕ)<3^i.val := by positivity
  omega

theorem norm_basis_distinct {g : Kˣ} (v : orderOf g=3^k-1) :
    Function.Injective (fun i : Fin k => (g:K)^(3^i.val)) := by
  intro i j e
  have w := orbit_power_inj g
    (mem_range.mpr (v.symm ▸ norm_basis_bound i) : 3^i.val ∈ range (orderOf g))
    (mem_range.mpr (v.symm ▸ norm_basis_bound j)) e
  exact Fin.ext (Nat.pow_right_injective (by decide : 2≤3) w)

theorem norm_separate {g : Kˣ} (v : orderOf g=3^k-1)
    (S : Finset (Fin k)) (c : Fin k → K)
    (z : ∀ x : K, ∑ i ∈ S, c i * x^(3^i.val) = 0) : ∀ i ∈ S, c i=0 := by
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a S u ih =>
    let d (i : Fin k) := c i * ((g:K)^(3^i.val) - (g:K)^(3^a.val))
    have e : ∀ x : K, ∑ i ∈ S, d i * x^(3^i.val) = 0 := by
      intro x
      have m := z ((g:K)*x)
      have r := congrArg (· * (g:K)^(3^a.val)) (z x)
      rw [sum_insert u] at m
      rw [sum_insert u,add_mul,Finset.sum_mul,zero_mul] at r
      calc
        _ = ∑ i ∈ S, c i*((g:K)*x)^(3^i.val) -
            ∑ i ∈ S, c i*x^(3^i.val)*(g:K)^(3^a.val) := by
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun i _ => by unfold d;rw [mul_pow];ring
        _ = 0 := by
          rw [mul_pow _ _ (3^a.val),show c a * ((g:K)^(3^a.val)*x^(3^a.val)) =
            c a*x^(3^a.val)*(g:K)^(3^a.val) by ring] at m
          exact sub_eq_zero.mpr (add_left_cancel (m.trans r.symm))
    have w : ∀ i ∈ S, c i=0 := by
      intro i hi
      have b : i≠a := by rintro rfl; contradiction
      exact (mul_eq_zero.mp (ih d e i hi)).resolve_right
        (sub_ne_zero.mpr ((norm_basis_distinct v).ne b))
    have p := z 1
    rw [sum_insert u,sum_eq_zero (fun i hi => by rw [w i hi,zero_mul]),add_zero,
      one_pow,mul_one] at p
    intro i hi
    rcases mem_insert.mp hi with rfl|r
    · exact p
    exact w i r

theorem norm_unique [Fintype K] (v : Fintype.card K=3^k) {c d : Fin k → K}
    (p : ∀ x, polyAdd c x=polyAdd d x) : c=d := by
  obtain ⟨g,r⟩ := orbit_generator K
  rw [v] at r
  have t : ∀ x : K, ∑ i, (c i-d i)*x^(3^i.val)=0 := by
    intro x
    simp only [sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr (p x)
  exact funext fun i => sub_eq_zero.mp (norm_separate r univ _ t i (mem_univ _))

end FormalResearch.Discrete.Tight.Packed
