import FormalResearch.Discrete.FanCutoffSharp

/-!
# Uniform over all densities above one half: exact alphabet cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u : ℕ}

theorem cut_edge_bound [Nonempty V] (r : ClusterRows A U W J i j)
    (hp : 0 < P) (q : Paths.density (gamePrior V) R = P)
    (f : gameFree (gamePrior V) R P U.card) :
    Spread A (gamePrior V) R ((Fintype.card V:ℝ)^(U.card+1)) := by
  obtain ⟨x,y,u,_,_,w,b⟩ := f
  have n : (1:ℝ) ≤ Fintype.card V :=
    by exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have t (i : Fin 2) (x : V) : 1 ≤ (Fintype.card V:ℝ)*(gamePrior V i).p x := by
    change 1 ≤ (Fintype.card V:ℝ)*(Fintype.card V:ℝ)⁻¹
    rw [mul_inv_cancel₀ (by positivity)]
  have l : P ≤ 1 := q ▸ Law.mass_one (block (gamePrior V)) R
  have j := game_point r hp q u n (le_refl 1) (le_refl 1) n
    (l.trans (t 1 x)) (by rwa [one_mul]) (by rwa [one_mul])
    ((pow_le_one₀ hp.le l).trans (t 0 y))
  rw [one_pow,one_pow,one_mul,← mul_assoc,← pow_succ,
    Nat.sub_add_cancel (card_pos.mpr ⟨_,(cluster_shared r).1⟩),← pow_succ] at j
  exact j


theorem cut_uniform [Nonempty V] (r : ClusterRows A U W J i j)
    (v : 2 ≤ U.card) (p : 1/2 < P) (q : Paths.density (gamePrior V) R = P)
    (g : Fintype.card V < 3*2^U.card) :
    Spread A (gamePrior V) R ((Fintype.card V:ℝ)^(U.card+1)) := by
  have f : gameFree (gamePrior V) R P U.card := by
    by_contra! z
    exact g.not_ge (cut_minimum rfl rfl q p v z)
  exact cut_edge_bound r (by linarith only [p]) q f

def cutSafe (a M : ℕ) :=
  ∃ C : ℝ, ∀ {V : Type} [Fintype V] [Nonempty V], Fintype.card V ≤ M →
    ∀ R, 1/2 < Paths.density (gamePrior V) R →
      ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b →
        Atomic (clusterPattern d (a-1) b) (gamePrior V) R C

theorem cut_exact (v : 2 ≤ a) : cutSafe a n ↔ n < 3*2^a := by
  constructor
  · rintro ⟨C,g⟩
    by_contra! z
    let m := 3*2^(a-1)
    have nm : NeZero m := ⟨by unfold m;positivity⟩
    have d : 2*m=3*2^a := by
      unfold m
      rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ a)]
    have s : Fintype.card (GameLetter m) ≤ n := by
      simpa only [GameLetter,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,d] using z
    have w := cut_matrix_density m
    have p : (1/2:ℝ) < 1/2+1/(2*(m:ℝ))^2 := lt_add_of_pos_right _ (by positivity)
    have t := (game_instance_iff (m:=a-1) (by positivity) w).mp
      ⟨C,g s (cutMatrix m) (by rwa [w])⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at t
    exact cut_matrix_no d.ge (by omega) t
  intro h
  refine ⟨(n:ℝ)^(a+1),?_⟩
  intro V _ _ size R p d b i j
  have u := (cluster_sizes d (a-1) b).2.1.trans (Nat.sub_add_cancel (by omega : 1 ≤ a))
  have t := cut_uniform (cluster_shape i j) (u.symm ▸ v) p rfl (by rw [u];exact size.trans_lt h)
  apply spread_atomic
  refine spread_enlarge t ?_
  rw [u]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast size) _

/-- There are 73 occupied cells on 12 letters, already enough
to force exponential loss at repeated width two. -/
theorem cut_twelve :
    cutSafe 2 11 ∧ ¬ cutSafe 2 12 ∧ cutArea (cutMatrix 6) = 73 ∧
      Paths.density (gamePrior (GameLetter 6)) (cutMatrix 6) = 73/144 ∧
      ¬ gameFree (gamePrior (GameLetter 6)) (cutMatrix 6) (73/144) 2 := by
  have q : (1/2:ℝ)+1/(2*(6:ℕ))^2=73/144 := by norm_num
  have t := cut_matrix_no (m:=6) (a:=2) (by decide) (by decide)
  rw [q] at t
  exact ⟨(cut_exact (by decide)).mpr (by decide),
    mt (cut_exact (by decide)).mp (by decide),cut_matrix_area 6,
    (cut_matrix_density 6).trans q,t⟩

end FormalResearch.Discrete.Paths.Fan
