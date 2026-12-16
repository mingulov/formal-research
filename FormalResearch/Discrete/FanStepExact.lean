import FormalResearch.Discrete.FanStepExtremal

/-!
# One extremizing row profile for every pair in the tail

The normalized inverse price is strictly increasing on every
irregular table. Hence no new optimizer appears when the degree
gap is small, or goes to infinity.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}
variable [Nontrivial V]

theorem irregular_normalized (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (uniformPair V) R = P) (hd : 2 ≤ d) (hk : d < k)
    (r : stepRoom (Fintype.card V) d) (u : ¬widthRows R) :
    starMass d (uniformPair V) R / widthBound (Fintype.card V) d <
    starMass k (uniformPair V) R / widthBound (Fintype.card V) k := by
  let x := (Fintype.card V:ℝ)
  have v : 2 ≤ x := by unfold x; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have g (t : ℕ) : 0 < widthBound x t := zero_lt_one.trans_le (widthBound_one (by linarith) t)
  let f (t : ℕ) := starMass t (uniformPair V) R / widthBound x t
  have inc (t : ℕ) (h : d ≤ t) : f t < f (t+1) := by
    have a := hd.trans h
    have b : 2 ≤ t+1 := by omega
    have s := step_room_mono v r h
    have l := irregular_step hp pl e a s u
    rw [contrast_retained a b hp pl e,step_gain_identity v s,
      div_lt_div_iff₀ (single_price b hp pl e).1 (g _)] at l
    exact (div_lt_div_iff₀ (g _) (g _)).mpr (by rwa [mul_comm (starMass (t+1) _ _) _])
  change f d < f k
  change d+1 ≤ k at hk
  induction k, hk using Nat.le_induction with
  | base => exact inc d le_rfl
  | succ k h ih => exact ih.trans (inc k (by omega))

theorem all_pairs_bound (hp : 0 < P) (pl : P < 1)
    (e : Paths.density (uniformPair V) R = P) (hd : 2 ≤ d) (hk : d < k)
    (r : stepRoom (Fintype.card V) d) :
    let x := (Fintype.card V:ℝ)
    let T := starContrast (uniformPair V) R d k
    T ≤ widthBound x d / widthBound x k ∧
    (T = widthBound x d / widthBound x k ↔ widthRows R) := by
  intro x T
  have v : 1 < x := by unfold x; exact_mod_cast (Fintype.one_lt_card (α:=V))
  have z := hd.trans hk.le
  by_cases u : widthRows R
  · have t := regular_contrast v (width_regular_iff.mpr u) hd z
    exact ⟨t.le,iff_of_true t u⟩
  have l := irregular_normalized hp pl e hd hk r u
  have g (t : ℕ) : 0 < widthBound x t := zero_lt_one.trans_le (widthBound_one v.le t)
  have a : T < widthBound x d / widthBound x k := by
    rw [div_lt_div_iff₀ (g _) (g _)] at l
    unfold T
    rw [contrast_retained hd z hp pl e,div_lt_div_iff₀ (single_price z hp pl e).1 (g _)]
    rwa [mul_comm (widthBound x d) _]
  exact ⟨a.le,iff_of_false a.ne u⟩

def pairResponses (V : Type) [Fintype V] [Nonempty V] (d k : ℕ) : Set ℝ :=
  {z | ∃ R : (Fin 2 → V) → Prop, 0 < Paths.density (uniformPair V) R ∧
    Paths.density (uniformPair V) R < 1 ∧ starContrast (uniformPair V) R d k = z}

theorem all_pairs_exact (V : Type) [Fintype V] [Nontrivial V]
    (hd : 2 ≤ d) (hk : d < k) (r : stepRoom (Fintype.card V) d) :
    let x := (Fintype.card V:ℝ)
    IsGreatest (pairResponses V d k) (widthBound x d / widthBound x k) ∧
    ∀ R : (Fin 2 → V) → Prop, 0 < Paths.density (uniformPair V) R →
      Paths.density (uniformPair V) R < 1 →
      (starContrast (uniformPair V) R d k = widthBound x d / widthBound x k ↔
       widthRows R) := by
  intro x
  have v : 1 < x := by unfold x; exact_mod_cast (Fintype.one_lt_card (α:=V))
  obtain ⟨i⟩ := (inferInstance : Nonempty V)
  obtain ⟨a,b,c,_⟩ := width_pp v
  have e := hole_density i v
  refine ⟨⟨⟨oneHole i,(a.trans b).trans_eq e.symm,e.trans_lt c,
    hole_contrast i v hd (hd.trans hk.le)⟩,?_⟩,fun R hp pl =>
      (all_pairs_bound hp pl rfl hd hk r).2⟩
  rintro _ ⟨R,hp,pl,rfl⟩
  exact (all_pairs_bound hp pl rfl hd hk r).1

end FormalResearch.Discrete.Paths.Fan
