import FormalResearch.Discrete.FanSpreadExact

/-!
# Joint binary boundedness with fully variable repetition counts
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n copies N : ι → ℕ}

def spreadSingles (m copies : ι → ℕ) :=
  ∃ t : ℕ, ∀ k, m k = 0 → copies k ≤ t

theorem spread_singles (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (size : ∀ k, 2 ≤ N k)
    (f : ∀ k, FiniteAll (clusterPattern (copies k) (m k) (n k)) (N k) C) :
    spreadSingles m copies := by
  let B := max 1 C
  refine ⟨⌈16*B^2⌉₊,?_⟩
  intro k u
  obtain ⟨len,i,_⟩ := cluster_sizes (copies k) (m k) (n k)
  have hp : (0:ℝ)<1/2 := by norm_num
  have h := spread_one_cost (cluster_shape (hd k) (s k)) (by omega) hp
    (show 1 ≤ B from le_max_left _ _) (phase_weaken (f k hp) (size k) (le_max_right _ _))
  rw [len] at h
  have v : (copies k:ℝ) ≤ (⌈16*B^2⌉₊:ℝ) :=
    (show (copies k:ℝ) ≤ 16*B^2 by linarith only [h]).trans (Nat.le_ceil _)
  exact_mod_cast v

theorem spread_joint (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k) :
    (∃ C : ℝ, ∀ k, FiniteAll (clusterPattern (copies k) (m k) (n k)) 2 C) ↔
      spreadSingles m copies ∧
      ∃ K : ℝ, 1 ≤ K ∧ ∀ k, (n k:ℝ)+1 ≤ K*((m k:ℝ)+1)*2^(m k+1) := by
  constructor
  · rintro ⟨C,f⟩
    let B := max 1 C
    have c : 1 ≤ B := le_max_left _ _
    refine ⟨spread_singles (N:=fun _ => 2) hd s (fun _ => le_rfl) f,32*B^2,by nlinarith only [c],?_⟩
    intro k
    obtain ⟨P,p,_,w⟩ := dichotomy_probe (m k) (n k+1)
    have h := dichotomy_necessary (cluster_shape (hd k) (s k)) p c
      (phase_weaken (f k p) le_rfl (le_max_right _ _))
    obtain ⟨_,i,j⟩ := cluster_sizes (copies k) (m k) (n k)
    rw [i,j] at h
    rw [Nat.cast_add,Nat.cast_one] at w
    exact w.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [h]) (by positivity)) (by positivity))
  rintro ⟨⟨t,z⟩,K,c,f⟩
  let B := max (2*K) (t:ℝ)
  have b : 1 ≤ B := (by linarith only [c] : 1 ≤ 2*K).trans (le_max_left _ _)
  refine ⟨exp (48*B),?_⟩
  intro k P hp V _ size p R e
  obtain ⟨len,i,j⟩ := cluster_sizes (copies k) (m k) (n k)
  refine spread_atomic (spread_binary (cluster_shape (hd k) (s k)) hp b ?_ ?_ size p R e)
  · rw [i,j]
    exact (dichotomy_width hp c (by push_cast; exact f k)).trans (le_max_left _ _)
  intro a
  rw [len]
  have v : (copies k:ℝ) ≤ t := by exact_mod_cast z k (by omega)
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ hp.le)).trans
    (v.trans (le_max_right _ _))

theorem spread_joint_independent (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k) :
    (∃ C : ℝ, ∀ k, FiniteAll (clusterPattern (copies k) (m k) (n k)) 2 C) ↔
      ∃ C : ℝ, ∀ k, SpreadAll (clusterPattern (copies k) (m k) (n k)) 2 C := by
  constructor
  · rintro ⟨C,f⟩
    refine ⟨exp (768*(max 1 C)^2),?_⟩
    intro k P p
    exact spread_upgrade (cluster_shape (hd k) (s k)) p (le_max_left _ _)
      (phase_weaken (f k p) le_rfl (le_max_right _ _))
  rintro ⟨C,f⟩
  refine ⟨C,?_⟩
  intro k P hp V _ size p R e
  exact spread_atomic (f k hp size p R e)

end FormalResearch.Discrete.Paths.Fan
