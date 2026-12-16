import FormalResearch.Discrete.FanRungLoad

/-!
# The one-hole subproblem over an entire cone

An exact supremum over the candidate family is bounded using
one test pair from below and two scalar certificates from above.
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

def rungResponses (n : ℝ) (d k : ℕ) : Set ℝ :=
  {z | ∃ D K : ℕ, 2 ≤ D ∧ D < K ∧ d*K ≤ k*D ∧ widthBound n D / widthBound n K = z}

def rungPeak (n : ℝ) (d k : ℕ) := sSup (rungResponses n d k)

theorem rung_realize [Nontrivial V] (f : widthRows R) :
    rungResponses (Fintype.card V) d k = {z | ∃ D K : ℕ, 2 ≤ D ∧ D < K ∧ d*K ≤ k*D ∧
      starContrast (uniformPair V) R D K = z} := by
  have g : 1 < (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=V))
  ext z
  constructor <;> rintro ⟨D,K,h,u,w,rfl⟩
  · exact ⟨D,K,h,u,w,regular_contrast g (width_regular_iff.mpr f) h (h.trans u.le)⟩
  exact ⟨D,K,h,u,w,(regular_contrast g (width_regular_iff.mpr f) h (h.trans u.le)).symm⟩

theorem rung_choice (v : 2 ≤ n) (hk : d < k) (z : sliceGrid d k e)
    (he : 2 ≤ e) (u : 1 ≤ j) :
    widthBound n (e*j) / widthBound n (e*j+j) ≤ rungPeak n d k := by
  have a : 1 ≤ n := by linarith
  apply le_csSup
  · refine ⟨widthTop n,?_⟩
    rintro _ ⟨D,K,_,_,_,rfl⟩
    exact (div_le_self (zero_le_one.trans (widthBound_one a D))
      (widthBound_one a K)).trans (min_le_left _ _)
  have b : 2 ≤ e*j := he.trans (Nat.le_mul_of_pos_right e u)
  have s := Nat.mul_le_mul_right j (slice_next hk z)
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at s
  exact ⟨e*j,e*j+j,b,Nat.lt_add_of_pos_right u,s,rfl⟩

theorem rung_upper (v : 2 ≤ n) (hd : 2 ≤ d) (hk : d < k)
    (z : sliceGrid d k e) (he : 2 ≤ e) (l : 2*widthQ n^(e-1) ≤ 1) (j : ℕ) :
    n^2 * (rungPeak n d k - 1) ≤
      max (n^2*(1-widthQ n^j)/widthQ n^j)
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
  rcases le_or_gt (a+1) j with g|g
  · apply le_trans _ (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left (sub_le_sub (rung_short v g D) le_rfl) f.le).trans_eq ?_
    field_simp
  apply le_trans _ (le_max_right _ _)
  have c := slice_lattice hk z (by omega) b
  have r : (e-1)*(a+1) ≤ D := by rw [Nat.mul_succ]; omega
  exact mul_le_mul_of_nonneg_left (rung_long v r l (by omega : 1 ≤ j+1) g) f.le

end FormalResearch.Discrete.Paths.Fan
