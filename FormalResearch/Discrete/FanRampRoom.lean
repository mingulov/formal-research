import FormalResearch.Discrete.FanRampGrid

/-!
# Space for the near-optimal jumps

Inflate the target tag rate by the d-th root of k cubed. It
provides space for all labels with density error O(1/k).
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {x B q : ℝ} {d k h : ℕ}

def rampTag (B : ℝ) (d k : ℕ) :=
  rootWidth B d * ((rootWidth k d)⁻¹)^3

theorem ramp_tag_pos (B : ℝ) (d k : ℕ) : 0 < rampTag B d k :=
  mul_pos (exp_pos _) (pow_pos (inv_pos.mpr (exp_pos _)) _)

theorem ramp_tag_size (hd : 2 ≤ d) (hk : 3 ≤ k) (v : 0 < B) :
    rampTag B d k ^ d = (k:ℝ)^3/B := by
  rw [rampTag,mul_pow,← pow_mul,mul_comm 3,pow_mul,inv_pow,root_width_power hd v,
    root_width_power hd (by positivity : 0 < (k:ℝ)),inv_inv,inv_mul_eq_div]

theorem ramp_room (hd : 2 ≤ d) (hk : 3 ≤ k) (v : 0 < B)
    (w : rampTag B d k ≤ q) (l : q ≤ 1) :
    ((q⁻¹)^d+2)*(k:ℝ)^2 ≤ B ∧
    k*(((q⁻¹)^d+2)*k/B) ≤ 3/k := by
  have p := ramp_tag_pos B d k
  have g := p.trans_le w
  have r : 0 < (k:ℝ) := by positivity
  have a : (3:ℝ) ≤ k := by exact_mod_cast hk
  have z : (q⁻¹)^d*k^3 ≤ B := by
    have m := pow_le_pow_left₀ p.le w d
    rw [ramp_tag_size hd hk v,div_le_iff₀ v] at m
    rw [inv_pow,inv_mul_eq_div,div_le_iff₀ (pow_pos g _),mul_comm B]
    exact m
  have y : 1 ≤ (q⁻¹)^d := one_le_pow₀ ((one_le_inv₀ g).mpr l)
  have f : ((q⁻¹)^d+2)*(k:ℝ)^3 ≤ 3*B := by
    linarith only [z,mul_le_mul_of_nonneg_right y (pow_nonneg r.le 3)]
  constructor
  · apply le_of_mul_le_mul_right _ r
    rw [mul_assoc,← pow_succ]
    exact f.trans (by rw [mul_comm B]; exact mul_le_mul_of_nonneg_right a v.le)
  rw [le_div_iff₀ r,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ v]
  linarith only [f]

theorem ramp_small (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d) (h : ℕ)
    (w : x < 1) : FreeJump V d (d+h) x := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  let p := uniformPair V
  let R (y : Fin 2 → V) := y 0 = v
  let P := (Fintype.card V:ℝ)⁻¹
  have a : 1 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=V)
  have u : 0 < P := inv_pos.mpr (zero_lt_one.trans a)
  have l : P < 1 := inv_lt_one_of_one_lt₀ a
  have f : rowMass p R = fun _ => P := by
    funext j
    change (uniform V).mass (fun i => i = v) = P
    exact Law.mass_single _ _
  have g : Paths.density p R = P := by
    rw [← row_mean]
    change (p 1).av (rowMass p R) = P
    rw [f,Law.av_const]
  have i : surviving p R P = 1 := by
    rw [surviving_event,f]
    simp [Law.mass,Law.av_const]
  have b := base_retained hd u l g
  rw [baseShare,i,min_eq_left ((one_le_div u).mpr l.le)] at b
  exact ⟨R,u.trans_eq g.symm,g.trans_lt l,
    le_antisymm (star_copy_value hd u l g).2.1 b,
    w.trans_le (jump_bound hd (Nat.le_add_right d h) u l g).1⟩

end FormalResearch.Discrete.Paths.Fan
