import FormalResearch.Discrete.ClockMasks

/-!
# The one surviving equation

Every extra role fixes both of its mask differences. Roles 0 and 1
then fix the remaining three differences, and require equality of
the corresponding trigger differences. The latter is the ternary
clock obstruction, not a second independent mask.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {k r l : ℕ} [NeZero l] {J : Type} {loc : Role k ≃ Fin r}
variable {u : Fin l → Role k → J} {B : TripleTable J} {M : Masks k J}

theorem extra_term (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (e : Fin k) (v : Fin k → PairTable J) :
    (∑ j, stepDiff loc (extra e) (readPair loc u (extra j) (core 0) (v j))) =
      pairDiff loc u (extra e) (core 0) (v e) := by
  rw [sum_eq_single_of_mem e (mem_univ _)]
  · rfl
  intro j _ hj
  exact pair_other loc u (by simp [extra,Ne.symm hj]) (by simp [extra,core]) _

theorem extra_changes (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (B : TripleTable J) (M : Masks k J) (e : Fin k) :
    changes loc u B M (extra e) =
      ((output loc u M).2.2.2.1 e,(output loc u M).2.2.2.2 e) := by
  have n (a : Fin 3) : extra e ≠ core a := by simp [extra,core]
  have z : stepDiff loc (extra e) (readTrigger loc u B) = 0 := by
    simp only [stepDiff,readTrigger,triple,seen_other loc u (n _),sub_self]
  rw [decompose,pair_other loc u (n 0) (n 2),pair_other loc u (n 1) (n 2),
    pair_other loc u (n 0) (n 1),z,extra_term,extra_term]
  simp [output]

theorem core_zero_changes (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (B : TripleTable J) (M : Masks k J)
    (h : ∀ a, changes loc u B M a = 0) :
    changes loc u B M (core 0) =
      ((output loc u M).2.1 + stepDiff loc (core 0) (readTrigger loc u B),
       (output loc u M).1 - stepDiff loc (core 0) (readTrigger loc u B)) := by
  have z (e : Fin k) := (extra_changes loc u B M e).symm.trans (h _)
  have ex (e : Fin k) :
      stepDiff loc (core 0) (readPair loc u (extra e) (core 0) (M.2.2.2.1 e)) = 0 := by
    rw [pair_opposite loc u (by simp [extra,core])]
    exact neg_eq_zero.mpr (congrArg Prod.fst (z e))
  have ey (e : Fin k) :
      stepDiff loc (core 0) (readPair loc u (extra e) (core 0) (M.2.2.2.2 e)) = 0 := by
    rw [pair_opposite loc u (by simp [extra,core])]
    exact neg_eq_zero.mpr (congrArg Prod.snd (z e))
  rw [decompose,pair_other (a:=core 1) (b:=core 2) loc u (by simp [core]) (by simp [core])]
  simp only [ex,ey,sum_const_zero,add_zero]
  rfl

theorem core_one_changes (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (B : TripleTable J) (M : Masks k J) :
    changes loc u B M (core 1) =
      ((output loc u M).2.2.1 + stepDiff loc (core 1) (readTrigger loc u B),
       -(output loc u M).1 + (output loc u M).2.2.1 - stepDiff loc (core 1) (readTrigger loc u B)) := by
  have n0 : (core 1 : Role k) ≠ core 0 := by simp [core]
  have n2 : (core 1 : Role k) ≠ core 2 := by simp [core]
  have ex (e : Fin k) : (core 1 : Role k) ≠ extra e := by simp [extra,core]
  rw [decompose,pair_other loc u n0 n2,pair_opposite loc u (Ne.symm n0)]
  simp only [pair_other loc u (ex _) n0,sum_const_zero,add_zero,zero_add]
  rfl

def required (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (B : TripleTable J) :
    Slots k Trice :=
  (stepDiff loc (core 0) (readTrigger loc u B), -stepDiff loc (core 0) (readTrigger loc u B),
    -stepDiff loc (core 1) (readTrigger loc u B),0,0)

theorem solve_clock {a b c x y : Trice} (h : (b+x,a-x) = (0:Duo))
    (g : (c+y,-a+c-y) = (0:Duo)) : a = x ∧ b = -x ∧ c = -y ∧ x = y := by
  have ea : a = x := sub_eq_zero.mp (congrArg Prod.snd h)
  have eb : b = -x := eq_neg_of_add_eq_zero_left (congrArg Prod.fst h)
  have ec : c = -y := eq_neg_of_add_eq_zero_left (congrArg Prod.fst g)
  refine ⟨ea,eb,ec,?_⟩
  have e : -a+c-y = 0 := congrArg Prod.snd g
  rw [ea,ec] at e
  have z : y+(y+y) = 0 := by
    calc
      _ = (3:Trice)*y := by ring
      _ = 0 := by rw [show (3:Trice) = 0 by decide,zero_mul]
  exact (sub_eq_zero.mp (show y-x = 0 by
    calc
      _ = (-x + -y - y) + (y+(y+y)) := by abel
      _ = _ := by rw [e,z,add_zero])).symm

theorem forced (h : ∀ a, changes loc u B M a = 0) :
    output loc u M = required loc u B ∧ ∑ t, B (triggerKey loc u t) = 0 := by
  obtain ⟨a,b,c,agree⟩ := solve_clock
    ((core_zero_changes loc u B M h).symm.trans (h _))
    ((core_one_changes loc u B M).symm.trans (h _))
  refine ⟨?_,sum_triggers loc u B agree⟩
  have z (e : Fin k) := (extra_changes loc u B M e).symm.trans (h _)
  exact Prod.ext a (Prod.ext b (Prod.ext c (Prod.ext
    (funext fun e => congrArg Prod.fst (z e)) (funext fun e => congrArg Prod.snd (z e)))))

end FormalResearch.Discrete.Tight
