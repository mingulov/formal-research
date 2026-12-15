import FormalResearch.Discrete.FanConeGrid

/-!
# A finite uniform table matches the optimized term

The loss of two lattice steps is paid by the single full row. Even
clipping to unit starting cost leaves enough mass for the comparison.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

theorem cone_round_cost (h : 2 ≤ n) : (n-1)*(1-widthQ n^2) < 1 := by
  have t : 0 < n-1 := by linarith
  have g : 0 < n := by linarith
  have e : 2*(n-1)*(1-widthQ n) < 1 := by
    unfold widthQ
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr h) t.le]
  linarith only [e,mul_nonneg t.le (sq_nonneg (1-widthQ n))]

theorem cone_round_start (h : 2 ≤ n) (v : x ≤ 1) (g : widthQ n^2*x ≤ widthQ n^D) :
    (n-1)*x < widthBound n D := by
  have l := (width_range (by linarith : 1 ≤ n))
  have p : 0 < n-1 := by linarith
  have w : 0 < n := by linarith
  apply lt_min
  · refine (mul_le_of_le_one_right p.le v).trans_lt ?_
    unfold widthTop
    field_simp
    linarith
  have y := mul_le_of_le_one_right (mul_nonneg p.le
    (sub_nonneg.mpr (pow_le_one₀ l.1 l.2.1.le (n:=2)))) v
  linarith only [y,cone_round_cost h,mul_le_mul_of_nonneg_left g p.le]

theorem cone_hole_bound (v : 2 ≤ n) (hd : 0 < d) (hk : d < k)
    (w : 1 < coneModel (n-1) d k) :
    ∃ D K : ℕ, 2 ≤ D ∧ D < K ∧ d*K ≤ k*D ∧
      coneModel (n-1) d k < widthBound n D / widthBound n K := by
  have p : 0 < n-1 := by linarith
  have l : 1 ≤ n := by linarith
  have g := (cone_contact p hd hk).1
  have t := cone_small_arg p hd hk w
  obtain ⟨D,K,h,r,f,a,b⟩ := cone_round hd hk (width_log v).1 (width_range l).2.1 g t
  have y := cone_round_start v (pow_le_one₀ g.le t.le) a
  have o : widthBound n K ≤ 1+(n-1)*coneArg (n-1) d k^k :=
    (min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left b p.le) _)
  have z := zero_lt_one.trans_le (widthBound_one l K)
  have i : coneModel (n-1) d k < widthBound n D / widthBound n K := by
    unfold coneModel
    dsimp only
    rw [div_lt_div_iff₀ (z.trans_le o) z]
    exact (mul_lt_mul_of_pos_right y z).trans_le (mul_le_mul_of_nonneg_left o
      (zero_le_one.trans (widthBound_one l D)))
  refine ⟨D,K,h,r.lt_of_ne ?_,f,i⟩
  rintro rfl
  rw [div_self z.ne'] at i
  exact w.not_ge i.le

theorem cone_hole [Nontrivial V] (v : V) (hd : 2 ≤ d) (hk : d < k) :
    let n := (Fintype.card V:ℝ)
    ∃ D K : ℕ, 2 ≤ D ∧ D < K ∧ d*K ≤ k*D ∧
      max 1 (coneModel (n-1) d k) ≤ starContrast (uniformPair V) (oneHole v) D K := by
  intro n
  have p : 1 < n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have h : 2 ≤ n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  rcases le_or_gt (coneModel (n-1) d k) 1 with l|l
  · obtain ⟨a,b,c,_⟩ := width_pp p
    rw [max_eq_left l]
    exact ⟨d,k,hd,hk,(Nat.mul_comm d k).le,
      (jump_bound hd hk.le (a.trans b) c (hole_density v p)).1⟩
  obtain ⟨D,K,y,r,g,t⟩ := cone_hole_bound h (by omega : 0 < d) hk l
  exact ⟨D,K,y,r,g,by rw [max_eq_right l.le,hole_contrast v p y (y.trans r.le)]; exact t.le⟩

end FormalResearch.Discrete.Paths.Fan
