import FormalResearch.Discrete.FanFiniteFloor

/-!
# Absorbing the finitely many sparse matrix sizes in one prefactor
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t : ℝ}

theorem finite_pad (ht : 1 < t) (n : 0 < α) (g : α < γ) (d : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℕ, ∃ z : ℝ, 1 ≤ z ∧ z^a ≤ K ∧
      (a:ℝ)/finiteSize t a ≤ (γ*z-α)*α^(d-1) := by
  obtain ⟨N,l⟩ := finite_gap ht n g d
  let T := 1+(N:ℝ)/(γ*α^(d-1))
  have p := n.trans g
  have w : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  refine ⟨T^N,one_le_pow₀ w,?_⟩
  intro a
  by_cases y : N ≤ a
  · exact ⟨1,le_rfl,by rw [one_pow]; exact one_le_pow₀ w,by simpa using l a y⟩
  refine ⟨T,w,pow_le_pow_right₀ w (le_of_not_ge y),?_⟩
  have e : (γ*T-α)*α^(d-1) = (γ-α)*α^(d-1)+N := by
    unfold T
    field_simp
    ring
  have k : (1:ℝ) ≤ finiteSize t a := by exact_mod_cast (finite_size ht a).1
  rw [e]
  exact (div_le_self (Nat.cast_nonneg a) k).trans
    ((Nat.cast_le.mpr (le_of_not_ge y)).trans
      (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr g.le) (pow_nonneg n.le _))))

theorem finite_adjust_rate (ht : 1 < t) (n : 0 < α) (g : α < γ)
    (f : 1 ≤ t*γ) (q : 0 ≤ Q) (l : Q ≤ 1) (v : Q^d*h*γ^d ≤ P^(d+1)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℕ, ∃ Z G : ℝ, 0 ≤ Z ∧ Z ≤ 1 ∧
      α ≤ G ∧ (a:ℝ)/finiteSize t a ≤ (G-α)*α^(d-1) ∧
      1 ≤ 2*(finiteSize t a:ℝ)*G^a ∧ Z^d*h*G^d ≤ P^(d+1) ∧ Q^a ≤ K*Z^a := by
  obtain ⟨K,k,b⟩ := finite_pad ht n g d
  refine ⟨K,k,?_⟩
  intro a
  obtain ⟨z,u,y,w⟩ := b a
  have nz := zero_lt_one.trans_le u
  have p := n.trans g
  have j := le_mul_of_one_le_right p.le u
  refine ⟨Q/z,γ*z,by positivity,(div_le_one nz).mpr (l.trans u),g.le.trans j,w,
    finite_occupancy_floor ht (p.le.trans j)
      (f.trans (mul_le_mul_of_nonneg_left j (zero_lt_one.trans ht).le)) a,?_,?_⟩
  · refine le_trans (le_of_eq ?_) v
    rw [div_pow,mul_pow]; field_simp
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact mul_comm (Q^a) (z^a) ▸ (mul_le_mul_of_nonneg_right y (pow_nonneg q a))

end FormalResearch.Discrete.Paths.Fan
