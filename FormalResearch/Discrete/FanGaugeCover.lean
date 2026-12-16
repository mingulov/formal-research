import FormalResearch.Discrete.FanTollSpectrum

/-!
# A three-letter cover that prices all copies jointly
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

theorem gauge_pin (r : Repeats A U J) (u : overlapPins A p μ P C) (hp : 0 < P) (x : V) :
    μ.mass (fun z => ∀ i ∈ J, z 0 i = x) ≤ C * ((p 0).p x/P^U.card)^J.card := by
  let T : Scope 2 I := sides ∅ J
  have t : pin T (fun _ _ => x) = fun z => ∀ i ∈ J, z 0 i = x := by
    funext z
    apply propext
    refine ⟨fun h => h 0,?_⟩
    intro g j i h
    fin_cases j
    · exact g i h
    exact (notMem_empty _ h).elim
  have e : Paths.price (paths A) T = U.card*J.card := by
    rw [Paths.price,Fin.sum_univ_two]
    change (∑ i ∈ J, paths A 0 i) + (∑ i ∈ (∅ : Finset I), paths A 1 i) = _
    rw [sum_empty,add_zero,repeat_right r]
  rw [← t,div_pow,← pow_mul,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),mul_comm]
  have m := u T (fun _ _ => x)
  rw [e,pin_mass,Fin.prod_univ_two] at m
  simpa [T,sides] using m

theorem gauge_cover (r : ClusterRows A U W J i j) {p : Fin 2 → Law (Fin 3)}
    (hp : 0 < P) (e : Paths.density p overlapRel = P) (g : Atomic A p overlapRel C) :
    1 ≤ C * (((p 0).p 0/P^U.card)^J.card +
      ((p 1).mass (fun v => v ≠ 2)/P)^W.card + (p 1).p 0/P) := by
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) overlapRel
  obtain ⟨ν,y,t⟩ := g
  have z : overlapPins A p ν P C := by rw [← e];exact t
  have b := overlap_left z hp pl {i} (fun x => x = 0)
  rw [Law.mass_single,card_singleton,pow_one] at b
  rw [mul_add,mul_add]
  refine le_trans ?_ (add_le_add (add_le_add
    (gauge_pin (cluster_repeats r) z hp 0)
    (overlap_left z hp pl W (fun v => v ≠ 2))) b)
  apply overlap_three
  intro x hx
  have v := y x hx
  rw [← scan_parents] at v
  have hj : parents A j = W := by rw [r.rows,if_neg r.separate,if_pos rfl]
  by_cases k : ∀ l ∈ J, x 0 l = 0
  · exact Or.inl k
  right
  by_cases a : x 0 j = 0
  · right
    push Not at k
    obtain ⟨l,hl,o⟩ := k
    obtain ⟨u,w⟩ := cluster_shared r
    have q : x 1 i ≠ 1 := by
      simpa [hit,overlapRel,sides,a] using v i j (by rwa [hj])
    have t : x 1 i ≠ 2 := by
      simpa [hit,overlapRel,sides,o] using v i l (by rwa [cluster_repeats r l hl])
    intro m h
    rw [mem_singleton.mp h]
    omega
  left
  intro l hl
  simpa [hit,overlapRel,sides,a] using v l j (by rwa [hj])

theorem gauge_test (r : ClusterRows A U W J i j) (hp : 0 < P)
    (l : L ≤ 1) (v : h ≤ 1) (o : 1 ≤ L+h) (n : 0 ≤ β) (k : β ≤ 1)
    (e : (1-β)*L+β*h = P) (f : FiniteAt A 3 P C) :
    1 ≤ C * ((β/P^U.card)^J.card + (L/P)^W.card + (L+h-1)/P) := by
  let p := sides (overlapEarlier L h l v o) (overlapLater β n k)
  have d : Paths.density p overlapRel = P := by
    rw [← (brush_means p overlapRel).2,← e]
    norm_num [p,brushCol,brushMark,Law.av,overlapRel,overlapLater,overlapEarlier,sides,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,Fin.sum_univ_succ,
      show (2:Fin 3) ≠ 1 by decide]
    ring
  have m := gauge_cover r hp d (f (by simp) _ _ d)
  have a : (p 1).mass (fun v => v ≠ 2) = L := by
    norm_num [p,Law.mass,Law.av,overlapEarlier,sides,Fin.sum_univ_succ,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  rw [a] at m
  exact m

end FormalResearch.Discrete.Paths.Fan
