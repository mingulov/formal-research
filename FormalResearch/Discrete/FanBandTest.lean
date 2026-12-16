import FormalResearch.Discrete.FanBandCover

/-!
# One binary instance tests all packets at a given scale
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U J : Finset I} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {s d D B : ℕ} {P C : ℝ}
variable {κ : Type} [DecidableEq κ] {S : Finset κ} {L H : κ → Finset I} {W : ℕ}
variable {ν : Law (Assignment 2 I Bool)} {α β : Law Bool} {a b : ℝ}

def bandTip (D : ℕ) : ℝ := 1 / (64*D)
def bandPenalty (D : ℕ) : ℝ := (1 - 2*bandTip D^2)⁻¹

theorem band_tip (d : 0 < D) :
    0 < bandTip D ∧ bandTip D ≤ 1/64 ∧ (D:ℝ)*bandTip D = 1/64 := by
  have k : (1:ℝ) ≤ D := by exact_mod_cast d
  unfold bandTip
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) (by linarith),by field_simp⟩

theorem band_penalty_gt (d : 0 < D) : 1 < bandPenalty D := by
  obtain ⟨n,b,_⟩ := band_tip d
  have p : 0 < 1 - 2*bandTip D^2 := by nlinarith
  exact (one_lt_inv₀ p).mpr (by nlinarith)

theorem band_density (w : 0 < W) :
    ∃ P : ℝ, 7/8 ≤ P ∧ P < 1 ∧ (W:ℝ)*(1-P)=1/8 ∧ 3/4 ≤ P^(2*W) := by
  let x : ℝ := 1 / (8*W)
  have k : (1:ℝ) ≤ W := by exact_mod_cast w
  have a : 0 < x := by unfold x; positivity
  have b : x ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have g : (W:ℝ)*x = 1/8 := by unfold x; field_simp
  refine ⟨1-x,by linarith,by linarith,by linarith,?_⟩
  have v := one_add_mul_le_pow (show -2 ≤ -x by linarith) (2*W)
  rw [Nat.cast_mul,Nat.cast_ofNat,← sub_eq_add_neg] at v
  linarith only [v,g]

theorem band_left (d : 0 < D) (hp : 7/8 ≤ P) (pl : P < 1)
    (w : (W:ℝ)*(1-P)=1/8) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ P ∧ x + (1-x)*bandTip D = P ∧
      (x/P)^W ≤ (1-4*bandTip D^2)^D := by
  let y := bandTip D
  obtain ⟨n,t,f⟩ := band_tip d
  have b : y ≤ 1/64 := t
  have c : 0 < y := n
  have m : (D:ℝ)*y = 1/64 := f
  have g : 0 < 1-y := by linarith
  let x := (P-y)/(1-y)
  have p : 0 < P := by linarith
  have x₀ : 0 ≤ x := div_nonneg (by linarith) g.le
  have e : x*(1-y)=P-y := div_mul_cancel₀ _ g.ne'
  have x₁ : x ≤ P := (div_le_iff₀ g).mpr (by nlinarith)
  refine ⟨x,x₀,x₁,?_,?_⟩
  · change x+(1-x)*y=P
    linarith only [e]
  have h : (1-P)*y ≤ 1-x/P := by
    apply le_of_mul_le_mul_left _ p
    rw [mul_sub P,mul_one,mul_div_cancel₀ _ p.ne']
    have v := mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr pl.le) c.le) pl.le
    linarith only [e,v,mul_le_mul_of_nonneg_right x₁ c.le]
  have l : y/8 ≤ (W:ℝ)*(1-x/P) := by
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg W),
      congrArg (fun u : ℝ => u*y) w]
  have r := capped_drop (div_nonneg x₀ p.le) ((div_le_one p).mpr x₁)
    (by positivity : 0 ≤ y/8) (by linarith) l
  have u := one_add_mul_le_pow (show -2 ≤ -(4*y^2) by nlinarith) D
  rw [← sub_eq_add_neg] at u
  change _ ≤ (1-4*y^2)^D
  linarith only [u,r,congrArg (fun t : ℝ => t*y) m]

theorem band_lower (g : BandPackets A S L H W D) (w : 0 < W) (d : 0 < D)
    (h : Universal A C) : bandPenalty D ^ S.card ≤ C := by
  obtain ⟨P,hp,pl,q,z⟩ := band_density w
  obtain ⟨x,u,v,e,l⟩ := band_left d hp pl q
  obtain ⟨n,t,_⟩ := band_tip d
  let α := coin x u (v.trans pl.le)
  let β := coin (bandTip D) n.le (by linarith)
  have a : Paths.density (sides α β) binary = P := by
    rw [side_density,coin_density]
    exact e
  have pos : 0 < P := by linarith
  have r : bandTip D/P^(2*W) ≤ 4/3*bandTip D :=
    (div_le_iff₀ (pow_pos pos _)).mpr (by nlinarith)
  have y := div_nonneg n.le (pow_nonneg pos.le (2*W))
  have k := band_cover g d pos pl.le a (a:=1-4*bandTip D^2) (b:=2*bandTip D^2)
    (by nlinarith) ((div_le_one pos).mpr v) l (r.trans (by linarith))
    (by change (bandTip D/P^(2*W))^2 ≤ _; nlinarith) (h _ _ (by rwa [a]))
  rw [show 1-4*bandTip D^2+2*bandTip D^2=1-2*bandTip D^2 by ring] at k
  rw [bandPenalty,inv_pow,inv_le_iff_one_le_mul₀ (pow_pos (by nlinarith : 0 < 1-2*bandTip D^2) _)]
  exact k

end FormalResearch.Discrete.Paths.Fan
