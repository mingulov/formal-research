import FormalResearch.Discrete.FanDichotomyTernary

/-!
# Three exact critical families and the bounded alphabet classification
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n N : ι → ℕ} {M : ℕ}

theorem dichotomy_ternary (hd : 2 ≤ d) (s : ∀ k, m k ≤ n k)
    (l : ∀ k, 3 ≤ N k) (u : ∀ k, N k ≤ M) :
    (∃ C : ℝ, ∀ k, FiniteAll (clusterPattern d (m k) (n k)) (N k) C) ↔
      ∃ x K : ℝ, 1 < x ∧ x < 2 ∧ 1 ≤ K ∧ ∀ k, (n k:ℝ)+1 ≤ K*x^(m k+1) := by
  constructor
  · rintro ⟨C,v⟩
    exact dichotomy_required (gD:=fun _ => d) (fun _ => by omega) s l v
  rintro ⟨x,K,h,g,k,w⟩
  exact dichotomy_uniform hd h g k s u w

/-- Widths b = a^r 2^a, with m = a−1. -/
def dichotomyWidth (r m : ℕ) := (m+1)^r*2^(m+1)-1

theorem dichotomy_widths (r m : ℕ) :
    m ≤ dichotomyWidth r m ∧ (dichotomyWidth r m:ℝ)+1 = ((m:ℝ)+1)^r*2^(m+1) := by
  have f : m+1 ≤ 2^(m+1) := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [pow_succ]; omega
  have w := f.trans (le_mul_of_one_le_left (Nat.zero_le _) (one_le_pow₀ (by omega) : 1 ≤ (m+1)^r))
  unfold dichotomyWidth
  exact ⟨by omega,by exact_mod_cast Nat.sub_add_cancel (show 1 ≤ (m+1)^r*2^(m+1) by omega)⟩

theorem dichotomy_binary (hd : 1 ≤ d) {r : ℕ} (u : r ≤ 1) :
    ∃ C : ℝ, ∀ m, FiniteAll (clusterPattern d m (dichotomyWidth r m)) 2 C := by
  refine (dichotomy_joint hd (fun m => (dichotomy_widths r m).1)).mpr ⟨1,le_rfl,?_⟩
  intro m
  rw [(dichotomy_widths r m).2,one_mul]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀
    (le_add_of_nonneg_left (Nat.cast_nonneg m)) u).trans_eq (pow_one _)) (by positivity)

theorem dichotomy_critical (hd : 2 ≤ d) (M : ℕ) :
    ∃ C : ℝ, ∀ P : ℝ, 0 < P → P ≤ 1/2 → ∀ m,
      FiniteAt (clusterPattern d m (dichotomyWidth 0 m)) M P C := by
  refine ⟨dichotomyBill d M 2,?_⟩
  intro P hp pl m V _ l p R e
  obtain ⟨len,i,j⟩ := cluster_sizes d m (dichotomyWidth 0 m)
  have v := dichotomy_widths 0 m
  have r := cluster_shape (by omega : 1 ≤ d) v.1
  have w : ((clusterW d m (dichotomyWidth 0 m)).card:ℝ) ≤
      1*(2:ℝ)^(clusterU d m (dichotomyWidth 0 m)).card := by
    rw [i,j]
    push_cast
    rw [v.2,pow_zero]
  have g := dichotomy_short (by omega) hp (by norm_num : (1:ℝ)<2) pl le_rfl w
  rw [one_mul] at g
  have t := dichotomy_capped r (by omega) hp g M l p R e
  rwa [len] at t

end FormalResearch.Discrete.Paths.Fan
