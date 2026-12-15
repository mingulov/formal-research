import FormalResearch.Discrete.FanWidePeak

/-!
# A single near-extremal support for all degree pairs

Use the table consisting of a full row and an otherwise diagonal
matrix. Its two independent priors may vary with the two degrees
and the precision, but not with the competing table or priors.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N d k : ℕ} {u q x n L : ℝ}

theorem universal_jump_table (g : 1 < x) :
    ∀ᶠ k : ℕ in atTop, ∀ {d : ℕ}, 2 ≤ d → d < k → ∀ N : ℕ,
      ∃ a : Fin 2 → Law (JumpLabel N), 0 < Paths.density a (jumpTable N) ∧
        Paths.density a (jumpTable N) < 1 ∧
        ∀ {V : Type} [Fintype V] {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop},
          Fintype.card V ≤ N+2 → 0 < Paths.density p R → Paths.density p R < 1 →
          starContrast p R d k < x * starContrast a (jumpTable N) d k := by
  obtain ⟨y,h,l⟩ := exists_between g
  have b := zero_lt_one.trans g
  filter_upwards [wide_upper h] with k t
  intro d hd hk N
  let m := (N:ℝ)+1
  have v : 1 ≤ m := le_add_of_nonneg_left (Nat.cast_nonneg N)
  have f := wide_model_pos v hd hk
  have i : y*wideModel m d k/x < wideModel m d k := by
    rw [div_lt_iff₀ b,mul_comm _ x]
    exact mul_lt_mul_of_pos_right l f
  obtain ⟨a,p₀,p₁,w⟩ := wide_lower N hd hk i
  refine ⟨a,p₀,p₁,?_⟩
  intro V _ p R e r u
  have j : (Fintype.card V:ℝ) ≤ m+1 := by
    have q : (Fintype.card V:ℝ) ≤ (N:ℝ)+2 := by exact_mod_cast e
    unfold m; linarith
  rw [div_lt_iff₀ b,mul_comm _ x] at w
  exact (t hd hk r u rfl j v).trans w

theorem weighted_no_binary_reduction (N : ℕ) (hd : 2 ≤ d) (hk : d < k)
    (w : weightedPeak 2 d k < wideModel (N+1) d k) :
    ∃ a : Fin 2 → Law (JumpLabel N), 0 < Paths.density a (jumpTable N) ∧
      Paths.density a (jumpTable N) < 1 ∧
      ∀ {V : Type} [Fintype V] {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop},
        Fintype.card V = 2 → 0 < Paths.density p R → Paths.density p R < 1 →
        starContrast p R d k < starContrast a (jumpTable N) d k := by
  obtain ⟨a,i,j,l⟩ := wide_lower N hd hk w
  refine ⟨a,i,j,?_⟩
  intro V _ p R s t u
  exact (le_csSup (weighted_ceiling 2 hd hk) ⟨V,inferInstance,p,R,s,t,u,rfl⟩).trans_lt l

end FormalResearch.Discrete.Paths.Fan
