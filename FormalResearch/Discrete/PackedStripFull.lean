import FormalResearch.Discrete.PackedStripBound

/-!
# Sharp projective fibers from the degree bound alone
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

open Polynomial

variable {V A B K : Type} [Fintype V] [Fintype A] [DecidableEq A] [DecidableEq B]

theorem strip_all_mass (f : V → A) : ∑ y, stripMass f y = Fintype.card V := by
  unfold stripMass
  rw [sum_comm]
  simp [stripWeight]

theorem strip_compose (F : V → A) (B' : A → B) (b : B) :
    stripMass (fun z => B' (F z)) b = ∑ y, stripMass F y * stripWeight (B' y) b := by
  unfold stripMass
  simp only [Finset.sum_mul]
  rw [sum_comm (f:=fun y z => stripWeight (F z) y * stripWeight (B' y) b)]
  apply sum_congr rfl
  intro z _
  rw [sum_eq_single_of_mem (F z) (mem_univ _)]
  · simp [stripWeight]
  intro y _ p
  rw [stripWeight,if_neg p.symm,zero_mul]

variable [Field K] [Fintype K] [Zero A] {R : ℕ}

omit [Fintype A] in
theorem strip_fiber_cap (F : K → A) (z : ∀ x, F x=0 ↔ x=0)
    (p : ∀ x y, F x=F y → x^(R+1)=y^(R+1)) (a : A) :
    stripMass F a + R*stripWeight 0 a ≤ R+1 := by
  by_cases d : a=0
  · simp [d,strip_mass,z,stripWeight,add_comm]
    rw [← Fintype.card_subtype,Fintype.card_subtype_eq]
  rw [stripWeight,if_neg (Ne.symm d),mul_zero,add_zero,strip_mass]
  by_cases e : ∃ x, F x=a
  · obtain ⟨x,rfl⟩ := e
    let P := X^(R+1)-C (x^(R+1))
    have t : P.natDegree=R+1 := natDegree_X_pow_sub_C
    have v : P≠0 := by intro y;rw [y,natDegree_zero] at t;omega
    refine (card_le_degree_of_subset_roots (p:=P) ?_).trans_eq t
    intro w hw
    rw [mem_roots v,IsRoot]
    simp [P,p w x (mem_filter.mp hw).2]
  push Not at e
  simp [e]

theorem strip_fiber_exact (q : Fintype.card K=R^2) (c : Fintype.card A=R)
    (F : K → A) (z : ∀ x, F x=0 ↔ x=0)
    (p : ∀ x y, F x=F y → x^(R+1)=y^(R+1)) (a : A) :
    stripMass F a + R*stripWeight 0 a = R+1 := by
  have d := strip_fiber_cap F z p
  by_contra h
  have b := sum_lt_sum (s:=univ) (fun x _ => d x)
    ⟨a,mem_univ _,lt_of_le_of_ne (d a) h⟩
  rw [sum_add_distrib,strip_all_mass,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    Nat.cast_id,c,q] at b
  have e : ∑ y : A, stripWeight 0 y=1 := by simp [stripWeight]
  rw [e] at b
  nlinarith

theorem strip_full (q : Fintype.card K=R^2) (c : Fintype.card A=R)
    (F : K → A) (z : ∀ x, F x=0 ↔ x=0)
    (p : ∀ x y, F x=F y → x^(R+1)=y^(R+1)) (B' : A → B) (b : B) :
    stripMass (fun x => B' (F x)) b + R*stripWeight (B' 0) b =
      (R+1)*stripMass B' b := by
  have e (a : A) := congrArg (· * stripWeight (B' a) b) (strip_fiber_exact q c F z p a)
  have w := sum_congr (s₁:=univ) rfl (fun a _ => e a)
  simp only [add_mul,← mul_sum,sum_add_distrib] at w
  rw [strip_compose]
  have t : ∑ a, R*stripWeight 0 a*stripWeight (B' a) b=R*stripWeight (B' 0) b := by
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · simp [stripWeight]
    intro a _ h
    rw [stripWeight,if_neg h.symm,mul_zero,zero_mul]
  rw [t,← add_mul] at w
  exact w

end FormalResearch.Discrete.Tight.Packed
