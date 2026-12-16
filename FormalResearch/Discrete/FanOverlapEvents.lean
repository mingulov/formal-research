import FormalResearch.Discrete.FanBridgeExact

/-!
# Comparing rectangular events with the earlier and later budgets
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

def overlapAll (U : Finset I) (F : V → Prop) (z : Assignment 2 I V) :=
  ∀ i ∈ U, F (z 1 i)

theorem overlap_all_mass (p : Fin 2 → Law V) (U : Finset I) (F : V → Prop) :
    (Paths.prior p).mass (overlapAll U F) = (p 1).mass F ^ U.card := by
  refine (first_marginal p (fun x => ∀ i ∈ U, F (x i))).trans ?_
  let f (i : I) (v : V) := i ∈ U → F v
  refine (block_mass (fun _ : I => p 1) f).trans ?_
  rw [← prod_subset (subset_univ U) (f:=fun i => (p 1).mass (f i)) ?_,← prod_const]
  · apply prod_congr rfl
    intro i hi
    simp only [f,hi,true_implies]
  intro i _ h
  simp [f,h,Law.mass,Law.av_const]

def overlapPins (A : Pattern 2 I E) (p : Fin 2 → Law V) (μ : Law (Assignment 2 I V))
    (P C : ℝ) :=
  ∀ T z, P^Paths.price (paths A) T * μ.mass (pin T z) ≤ C * (Paths.prior p).mass (pin T z)

theorem overlap_left (u : overlapPins A p μ P C) (hp : 0 < P) (pl : P ≤ 1)
    (U : Finset I) (F : V → Prop) :
    μ.mass (overlapAll U F) ≤ C * ((p 1).mass F / P)^U.card := by
  let T : Scope 2 I := sides U ∅
  have z := event_compare μ (Paths.prior p) T (u T) (overlapAll U F) (by
    intro z w h
    unfold overlapAll
    exact forall_congr' fun i => forall_congr' fun hi => by rw [h 1 i hi])
  rw [overlap_all_mass] at z
  have k : Paths.price (paths A) T ≤ U.card := by
    simpa [T] using band_pin_price (A:=A) (W:=0) (J:=∅) (by simp) U
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le pl k)
    (μ.mass_nonneg _)).trans z

theorem overlap_right (u : overlapPins A p μ P C) (hp : 0 < P) (i : I) (x : V) :
    μ.mass (fun z => z 0 i = x) ≤ C * ((p 0).p x / P^(parents A i).card) := by
  let T : Scope 2 I := sides ∅ {i}
  have t : pin T (fun _ _ => x) = fun z => z 0 i = x := by
    funext z
    apply propext
    refine ⟨fun h => h 0 i (mem_singleton_self i),?_⟩
    intro h j v hv
    fin_cases j
    · rw [mem_singleton.mp (show v ∈ ({i} : Finset I) from hv)]
      exact h
    exact (notMem_empty _ hv).elim
  have e : Paths.price (paths A) T = (parents A i).card := by
    simp [T,Paths.price,Fin.sum_univ_two,sides,later_price]
  rw [← t,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),mul_comm]
  have m := u T (fun _ _ => x)
  rw [e,pin_mass,Fin.prod_univ_two] at m
  simpa [T,sides] using m

theorem overlap_three (q : Law V) (F G H : V → Prop)
    (h : ∀ z, 0 < q.p z → F z ∨ G z ∨ H z) :
    1 ≤ q.mass F + q.mass G + q.mass H := by
  rw [Law.mass,Law.mass,Law.mass,← Law.av_add,← Law.av_add]
  conv_lhs => rw [← q.av_const 1]
  apply av_support_le
  intro x hx
  rcases h x hx with u|u|u <;> simp [u] <;> split_ifs <;> norm_num

end FormalResearch.Discrete.Paths.Fan
