import FormalResearch.Discrete.FanSpreadUniform

/-!
# A complete mixed-cap test and independent construction
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n copies N : ι → ℕ} {M : ℕ}

/-- Inputs m,n encode widths a=m+1 and b=n+1. The polynomial test is
redundant where three letters are available, but keeping it over all
binary-testable indices permits irregularly varying caps. -/
def spreadRates (m n copies N : ι → ℕ) :=
  (∃ t : ℕ, ∀ k, 2 ≤ N k → m k = 0 → copies k ≤ t) ∧
  (∃ B : ℝ, 1 ≤ B ∧ ∀ k, 2 ≤ N k → (n k:ℝ)+1 ≤ B*((m k:ℝ)+1)*2^(m k+1)) ∧
  ∃ x K : ℝ, 1 < x ∧ x < 2 ∧ 1 ≤ K ∧
    ∀ k, 3 ≤ N k → (n k:ℝ)+1 ≤ K*x^(m k+1)

theorem spread_required (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (f : ∀ k, FiniteAll (clusterPattern (copies k) (m k) (n k)) (N k) C) :
    spreadRates m n copies N := by
  have b : ∃ C : ℝ, ∀ j : {k // 2 ≤ N k},
      FiniteAll (clusterPattern (copies j.val) (m j.val) (n j.val)) 2 C := by
    refine ⟨C,?_⟩
    intro j P hp
    exact phase_weaken (f j.val hp) j.property le_rfl
  obtain ⟨⟨t,v⟩,B,c,w⟩ := (spread_joint (fun j : {k // 2 ≤ N k} => hd j.val)
    (fun j => s j.val)).mp b
  obtain ⟨x,K,a,l,g,u⟩ := dichotomy_required
    (fun j : {k // 3 ≤ N k} => hd j.val) (fun j => s j.val) (N:=fun j => N j.val)
    (fun j => j.property) (fun j => f j.val)
  exact ⟨⟨t,fun k h => v ⟨k,h⟩⟩,⟨B,c,fun k h => w ⟨k,h⟩⟩,
    x,K,a,l,g,fun k h => u ⟨k,h⟩⟩

theorem spread_trivial (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P) (u : Fintype.card V ≤ 1) :
    Spread A p R 1 := by
  have t := Fintype.card_le_one_iff.mp u
  obtain ⟨z,n⟩ : ∃ z, R z := by
    by_contra! v
    exact hp.ne' (e.symm.trans (Law.mass_empty _ v))
  have a (w : Fin 2 → V) : R w := (show z=w by funext j; exact t _ _) ▸ n
  have l : Paths.density p R = 1 := by simp [Paths.density,Law.mass,a,Law.av_const]
  simpa only [exp_zero] using spread_unity r l (le_refl (0:ℝ))

theorem spread_sufficient (hd : ∀ k, 1 ≤ copies k) (s : ∀ k, m k ≤ n k)
    (size : ∀ k, N k ≤ M) (g : spreadRates m n copies N) :
    ∃ C : ℝ, ∀ k, SpreadAll (clusterPattern (copies k) (m k) (n k)) (N k) C := by
  obtain ⟨⟨t,v⟩,⟨B,c,w⟩,x,K,a,l,z,u⟩ := g
  obtain ⟨F,h⟩ := spread_uniform (Nat.succ_pos M) a l z t
  let L := max (2*B) (t:ℝ)
  have r' : 1 ≤ L := (by linarith only [c] : 1 ≤ 2*B).trans (le_max_left _ _)
  refine ⟨max 1 (max F (exp (48*L))),?_⟩
  intro k P hp V _ q p R e
  have r := cluster_shape (hd k) (s k)
  obtain ⟨len,i,j⟩ := cluster_sizes (copies k) (m k) (n k)
  rcases lt_or_ge (N k) 2 with y|y
  · exact spread_enlarge (spread_trivial r hp e (by omega)) (le_max_left _ _)
  have d (o : (clusterU (copies k) (m k) (n k)).card = 1) :
      (clusterJ (copies k) (m k) (n k)).card ≤ t := by
    rw [len]
    exact v k y (by omega)
  rcases le_or_gt (N k) 2 with b|b
  · refine spread_enlarge (spread_binary r hp r' ?_ ?_ (q.trans b) p R e)
      ((le_max_right _ _).trans (le_max_right _ _))
    · rw [i,j]
      exact (dichotomy_width hp c (by push_cast; exact w k y)).trans (le_max_left _ _)
    intro o
    have m' : ((clusterJ (copies k) (m k) (n k)).card:ℝ) ≤ t := by exact_mod_cast d o
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (sub_le_self _ hp.le)).trans
      (m'.trans (le_max_right _ _))
  refine spread_enlarge (h _ _ _ _ _ _ r d ?_ hp ((q.trans (size k)).trans (Nat.le_succ _)) p R e)
    ((le_max_left _ _).trans (le_max_right _ _))
  rw [i,j]
  push_cast
  exact u k (by omega)

end FormalResearch.Discrete.Paths.Fan
