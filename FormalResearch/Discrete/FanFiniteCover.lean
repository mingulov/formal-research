import FormalResearch.Discrete.FanFiniteChance

/-!
# A path-budget test on only three times the number of labels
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

omit [Fintype I] [DecidableEq I] [NeZero m] in
theorem finite_hit_local (f : FiniteTable m) (U J : Finset I) (z x : Assignment 2 I (FiniteLetter m))
    (g : pin (sides U J) z x) : finiteHit f U J x ↔ finiteHit f U J z := by
  have e (i) (h : i ∈ U) : x 1 i = z 1 i := g 1 i h
  have a (i) (h : i ∈ J) : x 0 i = z 0 i := g 0 i h
  simp +contextual only [finiteHit,finiteHigh,finiteAccept,e,a]

theorem finite_cover (r : Repeats A U J) (ne : J.Nonempty) (hj : parents A j = W)
    (hi : i ∈ U) (hw : i ∈ W) (hp : 0 < P)
    {q w : Law (Fin 3)} {f : FiniteTable m}
    (e : Paths.density (sides (finiteSplit m q) (finiteSplit m w)) (finiteRel f) = P)
    (g : Atomic A (sides (finiteSplit m q) (finiteSplit m w)) (finiteRel f) C) :
    1 ≤ C * ((q.mass (fun r => r ≠ 2) / P)^W.card + q.p 0 / P +
      (q.mass (fun r => r ≠ 1))^U.card * finiteChance f w U J /
        P^(U.card*J.card+U.card)) := by
  let p := sides (finiteSplit m q) (finiteSplit m w)
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) (finiteRel f)
  obtain ⟨ν,y,t⟩ := g
  have z : overlapPins A p ν P C := by rw [← e]; exact t
  have a := overlap_left z hp pl W (fun x => x.1 ≠ 2)
  have b := overlap_left z hp pl {i} (fun x => x.1 = 0)
  have e₁ : (p 1).mass (fun x => x.1 ≠ 2) = q.mass (fun r => r ≠ 2) :=
    finite_first m q (fun r => r ≠ 2)
  have e₂ : (p 1).mass (fun x => x.1 = 0) = q.p 0 :=
    (finite_first m q (fun r => r = 0)).trans (q.mass_single 0)
  rw [e₁] at a
  rw [e₂,card_singleton,pow_one] at b
  have l := event_compare ν (Paths.prior p) (sides U J) (z _)
    (finiteHit f U J) (finite_hit_local f U J)
  have u₁ : Paths.price (paths A) (sides U J) = U.card*J.card+U.card := by
    rw [Paths.price,Fin.sum_univ_two]
    change (∑ j ∈ J, paths A 0 j) + (∑ i ∈ U, paths A 1 i) = _
    rw [repeat_right r,repeat_left r ne]
  rw [u₁,mul_comm,finite_prior q w f U J] at l
  rw [mul_add,mul_add,← mul_div_assoc C (_*_) (P^_)]
  refine le_trans ?_ (add_le_add (add_le_add a b) ((le_div_iff₀ (pow_pos hp _)).mpr l))
  apply overlap_three
  intro x hx
  have v := y x hx
  rw [← scan_parents] at v
  by_cases s : (x 0 j).1 = 0
  · right
    by_cases u : ∀ k ∈ J, (x 0 k).1 = 0
    · right
      refine ⟨u,fun l hl => ?_⟩
      have z' (k : I) (hk : k ∈ J) : (x 1 l).1 ≠ 1 ∧
          f ((x 1 l).2,(x 0 k).2) = true := by
        simpa [hit,finiteRel,sides,u k hk] using v l k (by rwa [r k hk])
      obtain ⟨k,hk⟩ := ne
      exact ⟨(z' k hk).1,fun k hk => (z' k hk).2⟩
    left
    push Not at u
    obtain ⟨k,hk,o⟩ := u
    intro l hl
    rw [mem_singleton.mp hl]
    have t' : (x 1 i).1 ≠ 1 ∧ f ((x 1 i).2,(x 0 j).2) = true := by
      simpa [hit,finiteRel,sides,s] using v i j (by rwa [hj])
    have a' : (x 1 i).1 ≠ 2 := by
      simpa [hit,finiteRel,sides,o] using v i k (by rwa [r k hk])
    omega
  left
  intro l hl
  simpa [hit,finiteRel,sides,s] using v l j (by rwa [hj])

end FormalResearch.Discrete.Paths.Fan
