import FormalResearch.Discrete.FanSliceNarrow

/-!
# All maximizing degrees and tables in the narrow regime

Equality detects both the first admissible degree increment and
the entire row-size profile, with no restriction on missing columns.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}
variable {e j : ℕ}

theorem slice_candidate [Nontrivial V] (hk : d < k) (z : sliceGrid d k e)
    (he : 2 ≤ e) (s : sliceRoom (Fintype.card V) e)
    (hD : 2 ≤ D) (hK : D < K) (rate : d*K ≤ k*D)
    (hp : 0 < Paths.density (uniformPair V) R) (pl : Paths.density (uniformPair V) R < 1) :
    let n := (Fintype.card V:ℝ)
    let T := starContrast (uniformPair V) R D K
    T ≤ 1+stepGain n e ∧ (T = 1+stepGain n e ↔ D=e ∧ K=e+1 ∧ widthRows R) := by
  intro n T
  have v : 2 ≤ n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
  obtain ⟨j,rfl⟩ : ∃ j, K = D+(j+1) := ⟨K-D-1,by omega⟩
  have b := slice_lattice hk z (by omega) rate
  have u : e ≤ D := by omega
  obtain ⟨w,a⟩ := all_pairs_bound hp pl rfl hD hK (step_room_mono v s.1 u)
  rcases Nat.eq_zero_or_pos j with g|g
  · subst j
    rcases u.eq_or_lt with y|y
    · subst D
      rw [step_gain_identity v s.1]
      simpa only [true_and] using And.intro w a
    have o : T < 1+stepGain n e := by
      refine w.trans_lt ?_
      linarith only [slice_first v s y]
    exact ⟨o.le,iff_of_false o.ne (fun t => y.ne t.1.symm)⟩
  have o : T < 1+stepGain n e := by
    refine w.trans_lt ?_
    linarith only [slice_long v s g b]
  exact ⟨o.le,iff_of_false o.ne (fun t => by omega)⟩

theorem slice_peak (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d)
    (hk : d < k) (z : sliceGrid d k e) (he : 2 ≤ e) (s : sliceRoom (Fintype.card V) e) :
    conePeak V d k = 1+stepGain (Fintype.card V) e ∧
      ∀ (R : (Fin 2 → V) → Prop) (D K : ℕ), 2 ≤ D → D < K → d*K ≤ k*D →
        0 < Paths.density (uniformPair V) R → Paths.density (uniformPair V) R < 1 →
        (starContrast (uniformPair V) R D K = conePeak V d k ↔
          D=e ∧ K=e+1 ∧ widthRows R) := by
  have v : 2 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=V))
  have a := cone_attained V hd hk
  have m : conePeak V d k = 1+stepGain (Fintype.card V) e := by
    apply le_antisymm
    · obtain ⟨R,D,K,p,q,r,h,l,t⟩ := a.1
      rw [← t]
      exact (slice_candidate hk z he s p q r h l).1
    obtain ⟨R,p,q,r⟩ := (all_pairs_exact V he (Nat.lt_succ_self e) s.1).1.1
    rw [step_gain_identity v s.1]
    exact a.2 ⟨R,e,e+1,he,Nat.lt_succ_self _,slice_next hk z,p,q,r⟩
  refine ⟨m,?_⟩
  intro R D K p q r h l
  rw [m]
  exact (slice_candidate hk z he s p q r h l).2

end FormalResearch.Discrete.Paths.Fan
