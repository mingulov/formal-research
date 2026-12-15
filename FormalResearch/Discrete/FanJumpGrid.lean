import FormalResearch.Discrete.FanJumpFree

/-!
# Choosing integer block sizes near the sharp clipping tangent

For fixed d<k, take the main letter near the corner of the k-star,
and the tag letters small enough to disappear at degree k.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {C S d k : ℕ} {u q y : ℝ}

theorem jump_floor (x : 0 < u) (l : u < 1) :
    ∀ᶠ C : ℕ in atTop, 1 ≤ ⌊u*C⌋₊ ∧ ⌊u*C⌋₊ < C := by
  have g : Tendsto (fun C : ℕ => u*(C:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop x tendsto_natCast_atTop_atTop
  filter_upwards [g.eventually_ge_atTop 1,eventually_gt_atTop 0] with n a b
  refine ⟨Nat.floor_pos.mpr a,?_⟩
  exact Nat.cast_lt.mp ((Nat.floor_le (zero_le_one.trans a)).trans_lt
    (mul_lt_of_lt_one_left (by positivity) l))

theorem jump_grid (hd : 2 ≤ d) (hk : d < k) (v : y < loss k) :
    ∃ C S : ℕ, 1 ≤ S ∧ S < C ∧ y*jumpTest (S/(C:ℝ)) (1/(C:ℝ)) d k < 1 := by
  have z := hd.trans hk.le
  obtain ⟨x,l,_⟩ := corner_spec z
  have g : Tendsto (fun C : ℕ => (C:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a : Tendsto (fun C : ℕ => (⌊corner k*C⌋₊:ℝ)/C) atTop (𝓝 (corner k)) :=
    (tendsto_nat_floor_mul_div_atTop x.le).comp g
  have b := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop g
  have f := (tendsto_const_nhds (x:=y)).mul
    ((((tendsto_const_nhds (x:=(1:ℝ))).sub a).add (a.pow k)).add
      ((b.pow (k-d)).add (b.pow k)))
  rw [zero_pow (by omega : k-d ≠ 0),zero_pow (by omega : k ≠ 0),add_zero,add_zero] at f
  have w : y * retained k < 1 := by
    rwa [loss,← one_div,lt_div_iff₀ (retained_spec z).1] at v
  obtain ⟨C,m,r⟩ := ((jump_floor x l).and (f.eventually (gt_mem_nhds w))).exists
  exact ⟨C,_,m.1,m.2,r⟩

theorem jump_fixed (hd : 2 ≤ d) (hk : d < k) (v : y < loss k) :
    ∃ n : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V],
      n ≤ Fintype.card V → FreeJump V d k y := by
  obtain ⟨C,S,t,c,w⟩ := jump_grid hd hk v
  let q := 1/(C:ℝ)
  let a := (q⁻¹)^d+2
  have g : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have b : Tendsto (fun n : ℕ => 1-(k:ℝ)*(a*C/n)) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (((tendsto_const_nhds (x:=a*C)).div_atTop g).const_mul (k:ℝ))
  obtain ⟨n,f⟩ := eventually_atTop.mp
    ((g.eventually_ge_atTop (a*(C:ℝ)^2)).and (b.eventually (lt_mem_nhds w)))
  refine ⟨n,fun V _ _ h => ?_⟩
  obtain ⟨z,l⟩ := f _ h
  exact jump_free (T:=1) (q:=q) V hd hk.le le_rfl t c rfl (by simp [q]) z l

end FormalResearch.Discrete.Paths.Fan
