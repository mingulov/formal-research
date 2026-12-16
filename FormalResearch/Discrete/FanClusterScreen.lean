import FormalResearch.Discrete.FanClusterFlags

/-!
# Charging all-high draws with and without a repeated letter
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m]

def clusterEvent (U J : Finset I) (z : Assignment 2 I (Badge m)) :=
  (∀ j ∈ J, flagged (z 0 j)) ∧ ∀ i ∈ U, clusterHigh (z 1 i) ∧
    ∀ j ∈ J, (z 1 i).2.2 (z 0 j).1.1 = true

omit [Fintype I] [DecidableEq I] [NeZero m] in
theorem cluster_local (U J : Finset I) (z x : Assignment 2 I (Badge m))
    (g : pin (sides U J) z x) : clusterEvent U J x ↔ clusterEvent U J z := by
  have e (i) (h : i ∈ U) : x 1 i = z 1 i := g 1 i h
  have f (i) (h : i ∈ J) : x 0 i = z 0 i := g 0 i h
  simp +contextual only [clusterEvent,e,f]

theorem cluster_slice (q : Law (Fin 3)) (u : Law Bool)
    (U J : Finset I) (y : I → Badge m) (g : ¬ letterRepeat J y) :
    (iid I (clusterEarlier m q u)).mass (fun x => clusterEvent U J (sides x y)) ≤
      (q.mass (fun r => r ≠ 1)*u.p true^J.card)^U.card *
      (if ∀ j ∈ J, flagged (y j) then 1 else 0) := by
  let f (i : I) := (y i).1.1
  have e : Set.InjOn f (↑J : Set I) := by
    intro i hi j hj eq
    by_contra v
    exact g ⟨(⟨i,hi⟩,⟨j,hj⟩),v,eq⟩
  by_cases b : ∀ j ∈ J, flagged (y j)
  · rw [if_pos b,mul_one]
    let H (z : Badge m) := clusterHigh z ∧ ∀ j ∈ J, z.2.2 (f j) = true
    have a : (clusterEarlier m q u).mass H =
        q.mass (fun r => r ≠ 1) * u.p true^J.card := by
      simpa only [H,f,forall_mem_image,card_image_of_injOn e] using cluster_many m q u (J.image f)
    let p := sides (clusterEarlier m q u) (marked m u)
    have h := overlap_all_mass p U H
    change (Paths.prior p).mass (fun z => (fun x => ∀ i ∈ U, H (x i)) (z 1)) = _ at h
    rw [first_marginal p (fun x => ∀ i ∈ U, H (x i))] at h
    change (iid I (clusterEarlier m q u)).mass (fun x => ∀ i ∈ U, H (x i)) =
      (clusterEarlier m q u).mass H ^ U.card at h
    rw [a] at h
    simpa only [clusterEvent,sides,one_ne_zero,↓reduceIte,and_iff_right b,H,f] using h.le
  rw [if_neg b,mul_zero]
  exact (Law.mass_empty _ (fun _ h => b h.1)).le

theorem cluster_prior (m : ℕ) [NeZero m] (q : Law (Fin 3)) (u v : Law Bool)
    (U J : Finset I) :
    (Paths.prior (I:=I) (sides (clusterEarlier m q u) (marked m v))).mass
        (clusterEvent U J) ≤
      (J.card:ℝ)^2*shortfall m +
        (q.mass (fun r => r ≠ 1)*u.p true^J.card)^U.card * v.p true^J.card := by
  rw [prior_average]
  change (iid I (clusterEarlier m q u)).av (fun x => (iid I (marked m v)).mass
    (fun y => clusterEvent U J (sides x y))) ≤ _
  rw [mass_flip _ _ (fun x y => clusterEvent U J (sides x y))]
  have a : (iid I (marked m v)).mass (fun y => ∀ j ∈ J, flagged (y j)) = v.p true^J.card := by
    let p := sides (marked m v) (marked m v)
    refine (first_marginal p (fun x => ∀ j ∈ J, flagged (x j))).symm.trans ?_
    exact (overlap_all_mass p J flagged).trans (by simp [p,sides,marked_flag])
  refine le_trans ?_ (add_le_add_left (letter_cost m v J) _)
  unfold Law.mass at a
  rw [← a,Law.mass,← Law.av_scale,← Law.av_add]
  apply Law.av_le
  intro y
  by_cases g : letterRepeat J y
  · rw [if_pos g]
    exact (Law.mass_one _ _).trans (le_add_of_nonneg_right (mul_nonneg
      (pow_nonneg (mul_nonneg (q.mass_nonneg _) (pow_nonneg (u.nn _) _)) _) (by split <;> norm_num)))
  rw [if_neg g,zero_add]
  by_cases a : ∀ j ∈ J, flagged (y j) <;>
    simpa [a,and_iff_right] using cluster_slice q u U J y g

end FormalResearch.Discrete.Paths.Fan
