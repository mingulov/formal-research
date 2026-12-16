import FormalResearch.Discrete.FanCutoffScan

/-!
# The integer scan classifies fixed-area uniform budgets
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u m c x y : ℕ} {F G : Finset (ℕ × ℕ)}

/-- The fixed-area property quantifies over *all* square incidence
matrices of order n and area e, with a single bound over both long
parameters. -/
def cutBounded (n e a : ℕ) :=
  ∃ C : ℝ, ∀ {V : Type} [Fintype V] [Nonempty V], Fintype.card V = n →
    ∀ R, cutArea R = e → ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b →
      Atomic (clusterPattern d (a-1) b) (gamePrior V) R C

theorem cut_failure [Nonempty V] (v : 1 ≤ a) (ne : 1 ≤ e)
    (z : Fintype.card V = n) (d : cutArea R = e)
    (h : ¬ gameFree (gamePrior V) R (Paths.density (gamePrior V) R) a) :
    cutScan n e a = true := by
  have nn : 1 ≤ n := z ▸ Fintype.card_pos
  have q := cut_density R
  rw [d,z] at q
  have hp : 0 < Paths.density (gamePrior V) R := by
    rw [q]
    have : 0 < n := nn
    have : 0 < e := ne
    positivity
  exact (cut_scan ne).mpr (cut_grid z d rfl hp h
    (fun _ u => (cut_floor nn ne v q).mpr u))

theorem cut_success [Nonempty V] (h : cutScan n e a = false)
    (v : 1 ≤ a) (ne : 1 ≤ e) (z : Fintype.card V = n) (d : cutArea R = e)
    (r : ClusterRows A U W J i j) (u : U.card = a) :
    Spread A (gamePrior V) R ((n:ℝ)^(a+1)) := by
  have hp : 0 < Paths.density (gamePrior V) R := by
    rw [cut_density,d]
    have : 0 < e := ne
    positivity
  have f : gameFree (gamePrior V) R (Paths.density (gamePrior V) R) a := by
    by_contra! p
    have g := cut_failure v ne z d p
    rw [h] at g
    contradiction
  rw [← z,← u]
  rw [← u] at f
  exact cut_edge_bound r hp rfl f

theorem cut_obstruction [NeZero n] (nn : 1 ≤ n) (ne : 1 ≤ e) (le : e ≤ n*n)
    (v : 1 ≤ a) (h : cutScan n e a = true) :
    ∃ R, cutArea R = e ∧
      ¬ gameFree (gamePrior (Fin n)) R (Paths.density (gamePrior (Fin n)) R) a := by
  have np : 0 < n := nn
  have ep : 0 < e := ne
  have p : 0 < (e:ℝ)/(n:ℝ)^2 := by positivity
  have l : (e:ℝ)/(n:ℝ)^2 ≤ 1 := by
    rw [div_le_one (by positivity),pow_two]
    exact_mod_cast le
  obtain ⟨k,t,b⟩ := (cut_scan ne).mp h
  obtain ⟨R,q,f⟩ := cut_lift nn ne v rfl p l b
  have z := q
  rw [cut_density,Fintype.card_fin,div_left_inj' (by positivity)] at z
  exact ⟨R,by exact_mod_cast z,by rwa [q]⟩

theorem cut_bounded_iff (nn : 1 ≤ n) (ne : 1 ≤ e) (le : e ≤ n*n) (v : 1 ≤ a) :
    cutBounded n e a ↔ cutScan n e a = false := by
  constructor
  · rintro ⟨C,g⟩
    by_contra! p
    have nz : NeZero n := ⟨Nat.ne_of_gt nn⟩
    obtain ⟨R,d,u⟩ := cut_obstruction nn ne le v (Bool.eq_true_of_not_eq_false p)
    have hp : 0 < Paths.density (gamePrior (Fin n)) R := by
      rw [cut_density,d]
      have : 0 < e := ne
      positivity
    have r := (game_instance_iff (m:=a-1) hp rfl).mp
      ⟨C,g (Fintype.card_fin n) R d⟩
    rw [Nat.sub_add_cancel v] at r
    exact u r
  intro h
  refine ⟨(n:ℝ)^(a+1),?_⟩
  intro V _ _ z R d i b u w
  exact spread_atomic (cut_success h v ne z d (cluster_shape u w)
    ((cluster_sizes i (a-1) b).2.1.trans (Nat.sub_add_cancel v)))

theorem cut_exponential (nn : 1 ≤ n) (ne : 1 ≤ e) (le : e ≤ n*n)
    (v : 1 ≤ a) (h : cutScan n e a = true) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V), Fintype.card V = n ∧
      ∃ (R : (Fin 2 → V) → Prop) (K : ℝ), cutArea R = e ∧ 1 < K ∧
      ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b → ∀ C : ℝ,
        Atomic (clusterPattern d (a-1) b) (gamePrior V) R C →
          K^min d b ≤ (n:ℝ)^2*C := by
  have nz : NeZero n := ⟨Nat.ne_of_gt nn⟩
  obtain ⟨R,d,u⟩ := cut_obstruction nn ne le v h
  have hp : 0 < Paths.density (gamePrior (Fin n)) R := by
    rw [cut_density,d]
    have : 0 < e := ne
    positivity
  obtain ⟨K,p,g⟩ := game_unbounded hp rfl u
  refine ⟨Fin n,inferInstance,inferInstance,Fintype.card_fin n,R,K,d,p,?_⟩
  intro i b t w C f
  obtain ⟨x,y,z⟩ := cluster_sizes i (a-1) b
  have l := g _ _ _ _ _ _ C (cluster_shape t w) (y.trans (Nat.sub_add_cancel v)) f
  rwa [x,z,Nat.add_sub_cancel,Fintype.card_fin] at l

end FormalResearch.Discrete.Paths.Fan
