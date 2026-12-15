import FormalResearch.Discrete.ShadowScan

/-!
# Two losses for a finite simple host

Opening with the diagonal gives a dimension bound. Opening with a
cube gives a density bound. Both retain the shadow entropy gain.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {r m : ℕ} {V E : Type} [Fintype V] [Fintype E]

variable [Nonempty V] {G : Finset (Finset V)}

theorem shadow_bounds (hr : 3 ≤ r) (hg : ∀ e ∈ G, e.card = r)
    (hp : 0 < edgeD r G) (m : ℕ) :
    0 < cycleD r m G ∧
    (m:ℝ)*r*(Fintype.card V:ℝ)⁻¹ ≤
      log (cycleD r m G) - r*(m+2:ℝ)*log (edgeD r G) +
      (r:ℝ)*(r+1)*log (Fintype.card V) + (3*(r:ℝ)-1)*log (edgeD r G) ∧
    (m:ℝ)*r*(Fintype.card V:ℝ)⁻¹ ≤
      log (cycleD r m G) - (r*(m+2:ℝ)+(r+1:ℝ)*2^r-4*r)*log (edgeD r G) := by
  let R := ordered r G
  let w : ↥R → Fin r → V := Subtype.val
  have hr' : 2 ≤ r := by omega
  have er : edgeD r G = (R.card:ℝ)/(Fintype.card V:ℝ)^r := by
    rw [edgeD,← ordered_card hg]
  have rc : 0 < (R.card:ℝ) := by
    by_contra! h
    exact hp.not_ge (er.trans_le (div_nonpos_of_nonpos_of_nonneg h (by positivity)))
  have ex := card_pos.mp (show 0 < R.card by exact_mod_cast rc)
  let : Nonempty ↥R := ⟨⟨ex.choose,ex.choose_spec⟩⟩
  let : NeZero r := ⟨by omega⟩
  have inj (x : ↥R) : Function.Injective (w x) := by
    have e := hg _ (mem_filter.mp x.property).2
    have a := (toEdge_bijective e (e := univ.image x.val) ⟨x.val,rfl⟩).1
    exact fun i j h => a (Subtype.ext h)
  have hz := shadow_loss hr inj
  obtain ⟨pos,s⟩ := diagonal_cost hz hr' m
  obtain ⟨p,hp',h,c⟩ := cube (w:=w) Subtype.val_injective
  have b := (shadow_cost hz hr' m hp' h).2
  have hit : cycleHoms r m G = homCount R m :=
    Fintype.card_congr (Equiv.subtypeEquiv (blocks m r V) (flat_iff G))
  have eq : (cycleHoms r m G:ℝ) = ∑ a, weight w m a := by
    rw [count (w:=w) Subtype.val_injective,Fintype.card_congr (labeling R m hr'),hit]
    rfl
  rw [← eq] at pos s b
  rw [Fintype.card_coe] at s b c
  rw [cycleD,er,Real.log_div pos.ne' (by positivity),
    Real.log_div rc.ne' (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  refine ⟨by positivity,by linarith only [s],?_⟩
  linarith only [b,mul_le_mul_of_nonneg_left c (show 0 ≤ (r:ℝ)+1 by positivity)]

theorem violation_size (hr : 3 ≤ r) (hg : ∀ e ∈ G, e.card = r)
    (hp : 0 < edgeD r G) (bad : cycleD r m G < edgeD r G ^ (r*(m+2))) :
    (m:ℝ) < ((r:ℝ)+1)*Fintype.card V*log (Fintype.card V) ∧
    (m:ℝ)*r < ((r+1:ℝ)*2^r-4*r)*Fintype.card V*(-log (edgeD r G)) := by
  obtain ⟨pos,s,t⟩ := shadow_bounds hr hg hp m
  have neg := Real.log_neg hp (edgeD_lt hg (by omega))
  have lose := Real.log_lt_log pos bad
  rw [Real.log_pow] at lose
  push_cast at lose
  have r1 : (3:ℝ) ≤ r := by exact_mod_cast hr
  have r0 : 0 < (r:ℝ) := by linarith
  have neg' := mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ (3*(r:ℝ)-1) by linarith) neg.le
  have nn : 0 < (Fintype.card V:ℝ)⁻¹ := by positivity
  constructor
  · apply lt_of_mul_lt_mul_right _ (mul_pos r0 nn).le
    have z : ((r:ℝ)+1)*Fintype.card V*log (Fintype.card V)*
        (r*(Fintype.card V:ℝ)⁻¹) = r*(r+1:ℝ)*log (Fintype.card V) := by field_simp
    rw [z]
    linarith only [s,neg',lose]
  apply lt_of_mul_lt_mul_right _ nn.le
  have z : ((r+1:ℝ)*2^r-4*r)*Fintype.card V*(-log (edgeD r G))*(Fintype.card V:ℝ)⁻¹ =
      ((r+1:ℝ)*2^r-4*r)*(-log (edgeD r G)) := by field_simp
  rw [z]
  linarith only [t,lose]

open Filter

theorem fixed_host_gain (hr : 3 ≤ r) (hg : ∀ e ∈ G, e.card = r)
    (hp : 0 < edgeD r G) :
    Tendsto (fun m => cycleD r m G / edgeD r G ^ (r*(m+2))) atTop atTop := by
  let c := ((r+1:ℝ)*2^r-4*r)*log (edgeD r G)
  have rpos : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have u : Tendsto (fun m : ℕ => (m:ℝ)*(r*(Fintype.card V:ℝ)⁻¹) + c) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  apply tendsto_atTop_mono _ (Real.tendsto_exp_atTop.comp u)
  intro m
  obtain ⟨pos,_,a⟩ := shadow_bounds hr hg hp m
  apply (Real.le_log_iff_exp_le (div_pos pos (pow_pos hp _))).mp
  rw [Real.log_div pos.ne' (pow_pos hp _).ne',Real.log_pow]
  push_cast
  unfold c
  linarith only [a]

end FormalResearch.Discrete.Tight
