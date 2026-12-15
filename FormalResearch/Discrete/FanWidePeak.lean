import FormalResearch.Discrete.FanWideLower

/-!
# The all-prior optimum for every alphabet and degree pair

Take a supremum rather than assuming an optimizer at positive
density. The denominator is an explicit scalar formula.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N d k : ℕ} {u q x n L : ℝ}

def weightedResponses (n d k : ℕ) : Set ℝ :=
  {z | ∃ (V : Type) (_ : Fintype V) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop),
    Fintype.card V = n ∧ 0 < Paths.density p R ∧ Paths.density p R < 1 ∧
    starContrast p R d k = z}

def weightedPeak (n d k : ℕ) := sSup (weightedResponses n d k)

theorem weighted_mem (a : WideWitness N d k x) :
    ∃ z ∈ weightedResponses (N+2) d k, x < z := by
  obtain ⟨p,h,t,b⟩ := a
  exact ⟨_,⟨JumpLabel N,inferInstance,p,jumpTable N,
    by simp [JumpLabel]; omega,h,t,rfl⟩,b⟩

theorem weighted_ceiling (n : ℕ) (hd : 2 ≤ d) (hk : d < k) :
    BddAbove (weightedResponses n d k) := by
  refine ⟨loss k,?_⟩
  rintro _ ⟨V,_,p,R,_,a,b,rfl⟩
  exact (jump_bound hd hk.le a b rfl).2.1

theorem weighted_lower (N : ℕ) (hd : 2 ≤ d) (hk : d < k) :
    wideModel (N+1) d k ≤ weightedPeak (N+2) d k := by
  by_contra! h
  obtain ⟨z,a,b⟩ := weighted_mem (wide_lower N hd hk h)
  exact b.not_ge (le_csSup (weighted_ceiling _ hd hk) a)

theorem weighted_upper (g : 1 < x) :
    ∀ᶠ k : ℕ in atTop, ∀ {d : ℕ}, 2 ≤ d → d < k → ∀ N : ℕ,
      weightedPeak (N+2) d k ≤ x * wideModel (N+1) d k := by
  filter_upwards [wide_upper g] with k t
  intro d hd hk N
  obtain ⟨z,a,_⟩ := weighted_mem (wide_trivial N hd hk zero_lt_one)
  apply csSup_le ⟨z,a⟩
  rintro _ ⟨V,_,p,R,e,v,b,rfl⟩
  have s : (Fintype.card V:ℝ) ≤ (N:ℝ)+1+1 := by rw [e,Nat.cast_add]; norm_num; linarith
  exact (t hd hk v b rfl s (le_add_of_nonneg_left (Nat.cast_nonneg N))).le

theorem weighted_profile (M : ℕ → ℕ) {D K : ℕ → ℕ}
    (a : Tendsto K atTop atTop) (b : ∀ᶠ i in atTop, 2 ≤ D i ∧ D i < K i) :
    Tendsto (fun i => weightedPeak (M i+2) (D i) (K i) /
      wideModel (M i+1) (D i) (K i)) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro y l
    filter_upwards [b] with i t
    have z := wide_model_pos (le_add_of_nonneg_left (Nat.cast_nonneg (M i))) t.1 t.2
    exact l.trans_le ((one_le_div z).mpr (weighted_lower (M i) t.1 t.2))
  intro y l
  obtain ⟨x,g,h⟩ := exists_between l
  filter_upwards [b,a.eventually (weighted_upper g)] with i t f
  have z := wide_model_pos (le_add_of_nonneg_left (Nat.cast_nonneg (M i))) t.1 t.2
  exact ((div_le_iff₀ z).mpr (f t.1 t.2 (M i))).trans_lt h

end FormalResearch.Discrete.Paths.Fan
