import FormalResearch.Discrete.FanTriangularScore

/-!
# Linear separation by a single set of probes

The greatest degree with nonzero coefficient cannot be
cancelled on its own probe.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


theorem probe_separation (w : Mobile m P → ProbeLaw)
    (h : ∀ i, TriTest i.val P (w i)) {v : Mobile m P → ℝ} (n : 0 < scoreSize v) :
    ∃ i, testScore v (w i) ≠ 0 := by
  obtain ⟨i,u,l⟩ := exists_max_image _ (fun j => j.val) (scoreSize_nonempty n)
  refine ⟨i,?_⟩
  rw [testScore,sum_eq_single i]
  · exact mul_ne_zero (mem_filter.mp u).2 (h i).2.1.ne'
  · intro j _ r
    by_cases b : v j = 0
    · rw [b,zero_mul]
    have k : j.val < i.val := lt_of_le_of_ne (l j (mem_filter.mpr ⟨mem_univ _,b⟩))
      (fun z => r (Subtype.ext z))
    rw [(h i).2.2 _ (mobile_spec j).2.1 (mobile_spec j).2.2 k,mul_zero]
  · exact fun z => False.elim (z (mem_univ i))

theorem scoreSize_cts : Continuous (scoreSize : (X → ℝ) → ℝ) :=
  continuous_finsetSum _ (fun i _ => (continuous_apply i).abs)

theorem scoreSize_compact : IsCompact {v : X → ℝ | scoreSize v = 1} := by
  have k : IsCompact (Set.Icc (fun _ : X => (-1:ℝ)) (fun _ => 1)) := isCompact_Icc
  apply k.of_isClosed_subset (isClosed_eq scoreSize_cts continuous_const)
  intro v hv
  have h (i : X) := abs_le.mp ((scoreSize_single v i).trans_eq (show scoreSize v = 1 from hv))
  exact ⟨fun i => (h i).1,fun i => (h i).2⟩

theorem testScore_cts (w : ProbeLaw) :
    Continuous (fun v : Mobile m P → ℝ => testScore v w) := by
  unfold testScore
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
end FormalResearch.Discrete.Paths.Fan
