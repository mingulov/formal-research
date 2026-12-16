import FormalResearch.Discrete.FanRungWindow

/-!
# A three-way finite bound at an integer reciprocal scale

Separate the boundary increment from both of its neighbors,
so that no rounding of a logarithmic cutoff is needed.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}
variable {e j : ℕ}
variable {t r : ℕ}

theorem rung_edge (v : 2 ≤ n) (hd : 2 ≤ d) (hk : d < k)
    (z : sliceGrid d k e) (he : 2 ≤ e) (l : 2*widthQ n^(e-1) ≤ 1) (j : ℕ) :
    n^2 * (rungPeak n d k - 1) ≤
      max (max (n^2*(1-widthQ n^(j-1))/widthQ n^(j-1))
        (n^2*(rungRatio n ((e-1)*j) j - 1)))
        (n^2*((j+1:ℕ) * ((n-1)*widthQ n^((e-1)*(j+1))) * (1-widthQ n))) := by
  have p := (width_log v).1
  have f : 0 < n^2 := by
    have : 0 < n := by linarith
    positivity
  rw [← le_div_iff₀' f,sub_le_iff_le_add]
  refine csSup_le ⟨_,d,k,hd,hk,(Nat.mul_comm d k).le,rfl⟩ ?_
  rintro _ ⟨D,K,h,u,b,rfl⟩
  rw [← sub_le_iff_le_add,le_div_iff₀' f]
  obtain ⟨a,rfl⟩ : ∃ a, K=D+(a+1) := ⟨K-D-1,by omega⟩
  have c := slice_lattice hk z (by omega) b
  have r : (e-1)*(a+1) ≤ D := by rw [Nat.mul_succ]; omega
  rcases lt_trichotomy (a+1) j with g|g|g
  · apply le_trans _ (le_max_left _ _)
    apply le_trans _ (le_max_left _ _)
    have s := rung_short v (show a+1 ≤ j-1 by omega) D
    refine (mul_le_mul_of_nonneg_left (sub_le_sub s le_rfl) f.le).trans_eq ?_
    field_simp
  · subst j
    apply le_trans _ (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    exact mul_le_mul_of_nonneg_left (sub_le_sub
      ((rung_bound v D _).trans (rung_order v r _)) le_rfl) f.le
  apply le_trans _ (le_max_right _ _)
  exact mul_le_mul_of_nonneg_left (rung_long v r l (by omega : 1 ≤ j+1) g) f.le

theorem rung_edge_lower (v : 2 ≤ n) (hk : d < k)
    (z : sliceGrid d k e) (he : 2 ≤ e) (u : 2 ≤ j) :
    max (n^2 * (widthBound n (e*(j-1)) / widthBound n (e*(j-1)+(j-1)) - 1))
      (n^2 * (widthBound n (e*j) / widthBound n (e*j+j) - 1)) ≤
      n^2 * (rungPeak n d k - 1) := by
  exact max_le
    (mul_le_mul_of_nonneg_left (sub_le_sub
      (rung_choice v hk z he (show 1 ≤ j-1 by omega)) le_rfl) (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (sub_le_sub
      (rung_choice v hk z he (show 1 ≤ j by omega)) le_rfl) (sq_nonneg _))

end FormalResearch.Discrete.Paths.Fan
