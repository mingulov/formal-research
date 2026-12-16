import FormalResearch.Discrete.FanRidgeUpper

/-!
# One pinned earlier site and all repeated labels
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

/-- A mixed pin charges an ordinary label on all d copies AND
the shared bridge on the other side, without an independence
assumption on the tested law. -/
theorem ridge_pin (r : ClusterRows A U W J i j) (u : overlapPins A p μ P C)
    (hp : 0 < P) (x y : V) :
    μ.mass (fun z => z 1 i=x ∧ ∀ k ∈ J, z 0 k=y) ≤
      C*(((p 1).p x/P)*((p 0).p y/P^U.card)^J.card) := by
  let T : Scope 2 I := sides {i} J
  let v : Assignment 2 I V := sides (fun _ => x) (fun _ => y)
  have t : pin T v = fun z => z 1 i=x ∧ ∀ k ∈ J, z 0 k=y := by
    funext z
    apply propext
    refine ⟨fun h => ⟨h 1 i (mem_singleton_self _),h 0⟩,?_⟩
    rintro ⟨a,b⟩ j k h
    fin_cases j
    · exact b k h
    rw [show k=i from mem_singleton.mp h]
    exact a
  obtain ⟨s,l⟩ := r.nonempty
  have e : Paths.price (paths A) T = U.card*J.card+1 := by
    rw [Paths.price,Fin.sum_univ_two]
    change (∑ k ∈ J, paths A 0 k) + (∑ k ∈ ({i} : Finset I), paths A 1 k) = _
    rw [sum_singleton,repeat_right (cluster_repeats r),
      active_price (show i ∈ parents A s by rw [cluster_repeats r s l];exact (cluster_shared r).1)]
  have m := u T v
  rw [e,pin_mass,Fin.prod_univ_two,t] at m
  simp only [T,v,sides,if_true,show (1:Fin 2) ≠ 0 by decide,if_false,
    prod_const,card_singleton,pow_one] at m
  rw [div_pow,← pow_mul,div_mul_div_comm,← mul_div_assoc,le_div_iff₀ (by positivity)]
  rw [pow_succ] at m
  linarith only [m]

theorem ridge_four (q : Law V) (F G H K : V → Prop)
    (h : ∀ z, 0 < q.p z → F z ∨ G z ∨ H z ∨ K z) :
    1 ≤ q.mass F + q.mass G + q.mass H + q.mass K := by
  rw [Law.mass,Law.mass,Law.mass,Law.mass,← Law.av_add,← Law.av_add,← Law.av_add]
  conv_lhs => rw [← q.av_const 1]
  apply av_support_le
  intro x hx
  rcases h x hx with u|u|u|u <;> simp [u] <;> split_ifs <;> norm_num

end FormalResearch.Discrete.Paths.Fan
