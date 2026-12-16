import FormalResearch.Discrete.FanCutoffRounding

/-!
# Uniform incidence matrices below the exact minimum obstruction size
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

/-! ### Integer area, the density-one endpoint and the strict real obstruction -/
section Excess

theorem cut_widen (h : CutGrid n e l s k t) (w : s ≤ r) :
    CutGrid n e l r k t :=
  ⟨h.left,h.right,h.many,h.high,h.cols,
    h.rows.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ w) _),h.wide⟩

theorem cut_full (nn : 1 ≤ n)
    (h : CutGrid n (n*n) l (cutFloor n (n*n) a) k t) (v : 1 ≤ a) :
    False := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0 < n from nn)
  have q : (1:ℝ) = ((n*n:ℕ):ℝ)/(n:ℝ)^2 := by push_cast;field_simp
  have d := (cut_floor nn (Nat.mul_pos nn nn) v q).mp
    (le_refl (cutFloor n (n*n) a))
  rw [one_pow,mul_one] at d
  have f : cutFloor n (n*n) a < n := by exact_mod_cast d
  have t := cut_B_relax h (Nat.mul_lt_mul_of_pos_left f nn) (Nat.zero_le _) h.high
  linarith only [t,nn]

theorem cut_subcritical (hp : 0 < P) (pl : P < 1) (v : 1 ≤ a)
    (q : Paths.density p R = P) (h : ¬ gameFree p R P a) : 2*P-1 < P^(a+1) := by
  by_contra! s
  obtain ⟨C,g⟩ := (game_safe_iff v hp pl).mpr s (Fintype.card V)
  have w := (game_instance_iff (m:=a-1) hp q).mp
    ⟨C,fun d b k j => g d b k j le_rfl p R q⟩
  rw [Nat.sub_add_cancel v] at w
  exact h w

theorem cut_area_range (nn : 1 ≤ n)
    (d : P = (e:ℝ)/(n:ℝ)^2) (p : 1/2 < P) (l : P ≤ 1) :
    1 ≤ e ∧ n*n < 2*e ∧ e ≤ n*n := by
  have f : (0:ℝ) < n := by exact_mod_cast (show 0 < n from nn)
  have z := (lt_div_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp (p.trans_eq d)
  have m := (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp (d.symm.trans_le l)
  have t : n*n < 2*e := by exact_mod_cast (by linarith only [z] : (n:ℝ)*n < 2*e)
  exact ⟨by omega,t,by exact_mod_cast (by linarith only [m] : (e:ℝ) ≤ n*(n:ℝ))⟩

end Excess

/-! ### Uniform incidence matrices below the exact minimum obstruction size -/
section Minimum

theorem cut_minimum [Nonempty V] (size : Fintype.card V = n) (area : cutArea R = e)
    (q : Paths.density (gamePrior V) R = P) (p : 1/2 < P) (v : 2 ≤ a)
    (h : ¬ gameFree (gamePrior V) R P a) : 3*2^a ≤ n := by
  have nn : 1 ≤ n := size ▸ Fintype.card_pos
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n from nn)
  have hp : 0 < P := by linarith only [p]
  have l : P ≤ 1 := q ▸ Law.mass_one (block (gamePrior V)) R
  have d := q.symm.trans (cut_density R)
  rw [size,area] at d
  obtain ⟨ne,more,le⟩ := cut_area_range nn d p l
  have z : 1 ≤ a := by omega
  obtain ⟨k,t,i⟩ := cut_grid size area q hp h
    (s:=cutFloor n e a) (fun _ u => (cut_floor nn ne z d).mpr u)
  have w := (cut_floor nn ne z d).mp (le_refl (cutFloor n e a))
  rcases lt_or_ge n 12 with g|g
  · have b := w.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le l v) np.le)
    exact (cut_small g le more (cut_widen i ((cut_floor nn ne (a:=2) (by decide) d).mpr b))).elim
  have pl : P < 1 := by
    rcases l.eq_or_lt with eq|u
    · have f := (div_eq_iff (by positivity : (n:ℝ)^2 ≠ 0)).mp (d.symm.trans eq)
      have f' : e=n*n := by exact_mod_cast (by linarith only [f] : (e:ℝ)=n*(n:ℝ))
      rw [f'] at i
      exact (cut_full nn i z).elim
    exact u
  by_contra! b
  have u : 3 ≤ a := by
    by_contra! f
    rw [show a=2 by omega] at b
    norm_num at b
    omega
  have x := w.trans (cut_scale u hp pl (cut_subcritical hp pl z q h) b)
  have m : cutFloor n e a ≤ 3 := by
    have f : cutFloor n e a < 4 := by exact_mod_cast x
    omega
  obtain ⟨c,_,j⟩ := cut_parity g more (cut_widen i m)
  have f : 2*P = 1+2/(n:ℝ)^2 := by
    rw [d]
    field_simp
    linarith only [show 2*(e:ℝ)=n*(n:ℝ)+2 by exact_mod_cast j]
  have s := w.trans_le (cut_round g c b z hp l f)
  have o : cutFloor n e a < 3 := by exact_mod_cast s
  exact cut_two g more (cut_widen i (by omega)) c

end Minimum

end FormalResearch.Discrete.Paths.Fan
