import FormalResearch.Discrete.FanRampRoom

/-!
# Finite comparison with the target scale

One scalar error factor works for every width. If rounding leaves
no room between the main and the tags, the normalized target is
already close to one and a one-column relation suffices.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {u B q x : ℝ} {S T d k h : ℕ}

def rampError (d h : ℕ) :=
  let k := d+h
  ((rootWidth k d)⁻¹ ^ 3)^h + ((h:ℝ)+2)*(loss k/k)

def rampNear (d h : ℕ) :=
  let k := d+h
  ((corner k-1/k) * (rootWidth k d)^3)^h

theorem ramp_cost (hk : 2 ≤ d+h) (B : ℝ) :
    let k := d+h
    retained k+((h:ℝ)+2)/k+rampTag B d k ^ h ≤ rampScale B d h * rampError d h := by
  intro k
  have v := (retained_spec hk).1
  have m : 0 < (k:ℝ) := by exact_mod_cast (show 0 < d+h by omega)
  have f : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ d+h by omega)
  obtain ⟨p,l⟩ := root_width_bounds d f
  have y := one_le_pow₀ (n:=h) (one_le_pow₀ (n:=3) ((one_le_inv₀ p).mpr l))
  have a := mul_le_mul_of_nonneg_left y v.le
  let E := ((h:ℝ)+2)*(loss k/k)
  have i : retained k*E = ((h:ℝ)+2)/k := by
    have r : 0 < retained k := v
    unfold E loss
    field_simp
  have z : 0 < loss k := inv_pos.mpr v
  have t : 0 ≤ rootWidth B d ^ h*E :=
    mul_nonneg (pow_nonneg (exp_pos _).le _) (by unfold E; positivity)
  rw [← i,rampTag,mul_pow]
  change _ ≤ (retained k+rootWidth B d ^ h)*(((rootWidth k d)⁻¹ ^ 3)^h+E)
  linarith only [a,t]

theorem ramp_tight (hk : 2 ≤ d+h) (p : 0 ≤ corner (d+h)-1/(d+h:ℕ))
    (m : corner (d+h)-1/(d+h:ℕ) ≤ u)
    (w : u ≤ rampTag B d (d+h)) :
    rampNear d h ≤ rampScale B d h := by
  let k := d+h
  have y : 0 < rootWidth k d := exp_pos _
  have g : (corner k - 1/k) * (rootWidth k d)^3 ≤ rootWidth B d := by
    rw [← le_div_iff₀ (pow_pos y 3),div_eq_mul_inv (rootWidth B d),← inv_pow]
    exact m.trans w
  exact (pow_le_pow_left₀ (mul_nonneg p (pow_nonneg y.le _)) g h).trans
    (le_add_of_nonneg_left (retained_spec hk).1.le)

theorem ramp_trial (V : Type) [Fintype V] [Nontrivial V] (hd : 3 ≤ d) (h : ℕ)
    (y : 0 ≤ x) (t : x < rampNear d h)
    (p : 0 ≤ corner (d+h)-1/(d+h:ℕ))
    (a : x*rampError d h < 1-3/(d+h:ℕ)) :
    FreeJump V d (d+h) (x/rampScale (Fintype.card V) d h) := by
  let B := (Fintype.card V:ℝ)
  let k := d+h
  let r := rampTag B d k
  let S := ⌊corner k*k⌋₊
  let T := gridTag r k
  let u := S/(k:ℝ)
  let q := T/(k:ℝ)
  have g : 2 ≤ d := by omega
  have j : 3 ≤ k := hd.trans (Nat.le_add_right _ _)
  have hk : 2 ≤ k := by omega
  have z := ramp_scale_pos g B h
  have v : 0 < r := ramp_tag_pos B d k
  have f : 0 < (k:ℝ) := by positivity
  obtain ⟨c,b,l,m⟩ := ramp_main hk (rfl : S = _) (rfl : u = _)
  obtain ⟨o,w,i⟩ := ramp_tag hk v.le (rfl : T = _) (rfl : q = _)
  by_cases e : T ≤ S
  · have s : q ≤ u := (div_le_div_iff_of_pos_right f).mpr (by exact_mod_cast e)
    obtain ⟨space,bill⟩ := ramp_room g j (show 0 < B by unfold B; positivity)
      w.le ((s.trans l).trans (corner_spec hk).2.1.le)
    refine jump_free (u:=u) (q:=q) V g (Nat.le_add_right _ _) o e c rfl rfl space ?_
    have L := ramp_test hk (rfl : k = d+h) v.le b l m w.le s i
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (L.trans (ramp_cost hk B))
      (div_nonneg y z.le)) ?_
    rw [← mul_assoc,div_mul_cancel₀ _ z.ne']
    exact a.trans_le (sub_le_sub_left bill _)
  have r' : u ≤ r := by
    rw [show u = S/(k:ℝ) by rfl,div_le_iff₀ f]
    have q' : S ≤ ⌊r*k⌋₊ := by unfold T gridTag at e; omega
    exact (Nat.cast_le.mpr q').trans (Nat.floor_le (by positivity))
  apply ramp_small V g h
  exact (div_lt_one z).mpr (t.trans_le (ramp_tight hk p m r'))

end FormalResearch.Discrete.Paths.Fan
