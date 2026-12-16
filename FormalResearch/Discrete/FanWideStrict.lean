import FormalResearch.Discrete.FanWideDouble

/-!
# A strict hierarchy of alphabet sizes

For each fixed n, the square of the optimal doubling response is
asymptotic to (n−1)L/4. The single table on any strictly larger
alphabet eventually beats all priors and tables on n letters.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N d k : ℕ} {u q x n L : ℝ}

theorem weighted_double (M : ℕ → ℕ) :
    Tendsto (fun d => weightedPeak (M d+2) d (d+d) / doubleModel (M d+1) d)
      atTop (𝓝 1) := by
  have a : Tendsto (fun d : ℕ => d+d) atTop atTop :=
    tendsto_atTop_mono (fun d => Nat.le_add_right d d) tendsto_id
  have b : ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧ d < d+d := by
    filter_upwards [eventually_ge_atTop 2] with d hd
    exact ⟨hd,by omega⟩
  apply (weighted_profile (D:=id) M a b).congr'
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [← double_model (le_add_of_nonneg_left (Nat.cast_nonneg (M d))) hd]
  rfl

theorem double_fixed (N : ℕ) :
    Tendsto (fun d => weightedPeak (N+2) d (d+d)^2 / loss (d+d))
      atTop (𝓝 (((N:ℝ)+1)/4)) := by
  have a : Tendsto (fun d : ℕ => d+d) atTop atTop :=
    tendsto_atTop_mono (fun d => Nat.le_add_right d d) tendsto_id
  have t := ((weighted_double (fun _ => N)).pow 2).mul_const (((N:ℝ)+1)/4)
  rw [one_pow,one_mul] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 2,(growth_unbounded.comp a).eventually_ge_atTop
    ((N:ℝ)+1)] with d hd g
  have p := zero_lt_one.trans_le (loss_ge (show 2 ≤ d+d by omega))
  change (N:ℝ)+1 ≤ loss (d+d) at g
  rw [doubleModel,if_pos g,div_pow,div_pow,Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

theorem double_strict {M N : ℕ} (a : M < N) :
    ∀ᶠ d : ℕ in atTop, ∃ p : Fin 2 → Law (JumpLabel N),
      0 < Paths.density p (jumpTable N) ∧ Paths.density p (jumpTable N) < 1 ∧
      ∀ {V : Type} [Fintype V] {b : Fin 2 → Law V} {R : (Fin 2 → V) → Prop},
        Fintype.card V = M+2 → 0 < Paths.density b R → Paths.density b R < 1 →
        starContrast b R d (d+d) < starContrast p (jumpTable N) d (d+d) := by
  have g : ((M:ℝ)+1)/4 < ((N:ℝ)+1)/4 := by
    have l : (M:ℝ) < N := by exact_mod_cast a
    linarith
  have t : Tendsto (fun d : ℕ => d+d) atTop atTop :=
    tendsto_atTop_mono (fun d => Nat.le_add_right d d) tendsto_id
  filter_upwards [eventually_ge_atTop 2,(double_fixed M).eventually_lt_const g,
    (growth_unbounded.comp t).eventually_ge_atTop ((N:ℝ)+1)] with d hd f l
  have hk : d < d+d := by omega
  have z := zero_lt_one.trans_le (loss_ge (show 2 ≤ d+d by omega))
  have b : weightedPeak (M+2) d (d+d) < wideModel (N+1) d (d+d) := by
    change (N:ℝ)+1 ≤ loss (d+d) at l
    rw [double_model (le_add_of_nonneg_left (Nat.cast_nonneg N)) hd,doubleModel,if_pos l]
    rw [div_lt_iff₀ z] at f
    have j := Real.sq_sqrt (by positivity : 0 ≤ ((N:ℝ)+1)*loss (d+d))
    nlinarith only [j,f,Real.sqrt_nonneg (((N:ℝ)+1)*loss (d+d))]
  obtain ⟨p,v,u,w⟩ := wide_lower N hd hk b
  refine ⟨p,v,u,?_⟩
  intro V _ q R c i j
  exact (le_csSup (weighted_ceiling _ hd hk) ⟨V,inferInstance,q,R,c,i,j,rfl⟩).trans_lt w

end FormalResearch.Discrete.Paths.Fan
