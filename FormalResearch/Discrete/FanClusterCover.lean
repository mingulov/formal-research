import FormalResearch.Discrete.FanClusterScreen

/-!
# The three necessary cylinders at a shared site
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

theorem cluster_cover (r : Repeats A U J) (ne : J.Nonempty) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P)
    {q : Law (Fin 3)} {u v : Law Bool}
    (e : Paths.density (sides (clusterEarlier m q u) (marked m v)) clusterRel = P)
    (g : Atomic A (sides (clusterEarlier m q u) (marked m v)) clusterRel C) :
    1 ≤ C * ((q.mass (fun r => r ≠ 2) / P)^W.card + q.p 0 / P +
      ((J.card:ℝ)^2*shortfall m +
        (q.mass (fun r => r ≠ 1)*u.p true^J.card)^U.card*v.p true^J.card) /
        P^(U.card*J.card+U.card)) := by
  let p := sides (clusterEarlier m q u) (marked m v)
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) clusterRel
  have c := zero_le_one.trans (cap_ge_one g)
  obtain ⟨ν,f,t⟩ := g
  have z : overlapPins A p ν P C := by rw [← e]; exact t
  have a := overlap_left z hp pl W clusterLow
  have b := overlap_left z hp pl {i} (fun x => clusterHigh x ∧ clusterLow x)
  simp only [p,sides,one_ne_zero,↓reduceIte,cluster_low,cluster_inter,card_singleton,pow_one] at a b
  have l := event_compare ν (Paths.prior p) (sides U J) (z _)
    (clusterEvent U J) (cluster_local U J)
  have u₁ : Paths.price (paths A) (sides U J) = U.card*J.card+U.card := by
    rw [Paths.price,Fin.sum_univ_two]
    change (∑ j ∈ J, paths A 0 j) + (∑ i ∈ U, paths A 1 i) = _
    rw [repeat_right r,repeat_left r ne]
  rw [u₁] at l
  have d := l.trans (mul_le_mul_of_nonneg_left (cluster_prior m q u v U J) c)
  rw [mul_add,mul_add,← mul_div_assoc C (_+_) (P^_)]
  rw [mul_comm] at d
  refine le_trans ?_ (add_le_add (add_le_add a b) ((le_div_iff₀ (pow_pos hp _)).mpr d))
  apply overlap_three
  intro x hx
  have y := f x hx
  rw [← scan_parents] at y
  by_cases s : flagged (x 0 j)
  · right
    by_cases w : ∀ k ∈ J, flagged (x 0 k)
    · right
      refine ⟨w,fun l hl => ?_⟩
      have z' (k : I) (hk : k ∈ J) : clusterHigh (x 1 l) ∧
          (x 1 l).2.2 (x 0 k).1.1 = true := by
        simpa [hit,clusterRel,sides,w k hk] using y l k (by rwa [r k hk])
      obtain ⟨k,hk⟩ := ne
      exact ⟨(z' k hk).1,fun k hk => (z' k hk).2⟩
    left
    push Not at w
    obtain ⟨k,hk,o⟩ := w
    intro l hl
    rw [mem_singleton.mp hl]
    have t' : clusterHigh (x 1 i) ∧ (x 1 i).2.2 (x 0 j).1.1 = true := by
      simpa [hit,clusterRel,sides,s] using y i j (by rwa [hj])
    exact ⟨t'.1,by simpa [hit,clusterRel,sides,o] using y i k (by rwa [r k hk])⟩
  left
  intro l hl
  simpa [hit,clusterRel,sides,s] using y l j (by rwa [hj])

end FormalResearch.Discrete.Paths.Fan
