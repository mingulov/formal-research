import FormalResearch.Discrete.FanJumpStrict

/-!
# One extra leaf can cause the entire loss

Work with actual witnesses, whose d-star is free. The hypothesis
only compares scalar inputs, before constructing the relation.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {C T S d k : ℕ} {u q y : ℝ} {V : Type} [Fintype V] [Nontrivial V]

def FreeJump (V : Type) [Fintype V] [Nonempty V] (d k : ℕ) (y : ℝ) :=
  ∃ R : (Fin 2 → V) → Prop, 0 < Paths.density (uniformPair V) R ∧
    Paths.density (uniformPair V) R < 1 ∧
    starMass d (uniformPair V) R = 1 ∧ y < starContrast (uniformPair V) R d k

theorem jump_below_peak (a : FreeJump V d k y) : y < peakRatio V d k := by
  obtain ⟨R,g,f,_,v⟩ := a
  exact v.trans_le ((peak_attained V d k).2 ⟨R,g,f,rfl⟩)

theorem jump_free (V : Type) [Fintype V] [Nonempty V]
    (hd : 2 ≤ d) (hk : d ≤ k) (t : 1 ≤ T) (s : T ≤ S) (c : S < C)
    (a : u = S/(C:ℝ)) (e : q = T/(C:ℝ))
    (b : ((q⁻¹)^d+2)*(C:ℝ)^2 ≤ (Fintype.card V:ℝ))
    (w : y*jumpTest u q d k < 1-k*(((q⁻¹)^d+2)*C/(Fintype.card V:ℝ))) :
    FreeJump V d k y := by
  have x : 0 < (C:ℝ) := by exact_mod_cast (show 0 < C by omega)
  have f : 0 < q := by rw [e]; positivity
  obtain ⟨o,z,m⟩ := jump_tags f hk
  let N := jumpTags q d
  let H := C-S
  let n := (Fintype.card V:ℝ)
  let L := jumpMean n N H S C T
  have g : (N+1)*C^2 ≤ Fintype.card V := by
    exact_mod_cast ((mul_le_mul_of_nonneg_right m (sq_nonneg (C:ℝ))).trans b)
  have h : 1 ≤ H := by unfold H; omega
  have i : H + S = C := Nat.sub_add_cancel c.le
  obtain ⟨r,l⟩ := jump_room (H:=(H:ℝ)) (T:=T) (S:=S) (C:=C) (n:=n)
    (by exact_mod_cast h) (by exact_mod_cast t) (by exact_mod_cast s)
    (by exact_mod_cast i) (Nat.cast_nonneg N) (by unfold n; exact_mod_cast g)
  obtain ⟨R,E,hp,pl,G⟩ := jump_square V h t s i g
  have A : starMass d (uniformPair V) R = 1 :=
    (G d hd).trans (jump_flat (T:=T) (D:=N) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      r.pos r.thick (Nat.cast_nonneg _) (by rw [← e]; exact o))
  refine ⟨R,E.trans_gt hp,E.trans_lt pl,A,?_⟩
  by_contra! p
  have yn := zero_le_one.trans ((jump_bound hd hk hp pl E).1.trans p)
  rw [contrast_retained hd (hd.trans hk) hp pl E,A,div_le_iff₀
    (single_price (hd.trans hk) hp pl E).1] at p
  have j : 0 ≤ L/C := (div_pos r.pos x).le
  apply w.not_ge
  refine le_trans ?_ ((jump_mean_power k j l).trans ?_)
  · change 1-↑k*(((q⁻¹)^d+2)*C/n) ≤ 1-↑k*(((N:ℝ)+1)*C/n)
    gcongr
  refine (le_mul_of_one_le_right (pow_nonneg j k) p).trans ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ yn
  refine ((mul_le_mul_of_nonneg_left ((G k (hd.trans hk)).trans_le (min_le_right _ _))
    (pow_nonneg j k)).trans (jump_curve_scale (Nat.cast_nonneg _) r.pos r.thick
    (by omega) _ _ _)).trans ?_
  have h' : (H:ℝ)/(C:ℝ) = 1-u := by
    unfold H
    rw [Nat.cast_sub c.le,a,sub_div,div_self x.ne']
  rw [jumpCurve,h',← a,← e,jumpTest]
  exact add_le_add_right z _

theorem jump_trial (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d) (hk : d ≤ k)
    (t : 1 ≤ T) (s : T ≤ S) (c : S < C)
    (a : u = S/(C:ℝ)) (e : q = T/(C:ℝ))
    (b : ((q⁻¹)^d+2)*(C:ℝ)^2 ≤ (Fintype.card V:ℝ)) :
    1-k*(((q⁻¹)^d+2)*C/(Fintype.card V:ℝ)) ≤ peakRatio V d k * jumpTest u q d k := by
  apply not_lt.mp
  intro w
  exact lt_irrefl _ (jump_below_peak (jump_free V hd hk t s c a e b w))

end FormalResearch.Discrete.Paths.Fan
