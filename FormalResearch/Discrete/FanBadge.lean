import FormalResearch.Discrete.FanTagCap

/-!
# Rare universal symbols and independent ordinary permissions

A left draw consists of a uniform letter plus an independent flag.
Each right draw accepts flagged letters and an IID subset of letters.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


abbrev Badge (m : ℕ) := Inc m × Bool × (Letter m → Bool)

variable {m : ℕ} [NeZero m]

def marked (m : ℕ) [NeZero m] (q : Law Bool) : Law (Badge m) :=
  ((printLaw m).independent q).map fun z => (z.1,z.2,fun _ => false)

def permissions (m : ℕ) [NeZero m] (b : Law Bool) : Law (Badge m) :=
  (iid (Letter m) b).map (fun y => ((0,∅),false,y))

def markPrior (m : ℕ) [NeZero m] (q b : Law Bool) :=
  sides (marked m q) (permissions m b)

def flagged (z : Badge m) := z.2.1 = true

def markAllows (z : Fin 2 → Badge m) := flagged (z 1) ∨ (z 0).2.2 (z 1).1.1 = true

theorem marked_flag (m : ℕ) [NeZero m] (q : Law Bool) :
    (marked m q).mass flagged = q.p true := by
  rw [marked,Law.mass_map,Law.independent_mass]
  change (printLaw m).av (fun _ => q.mass (fun y => y = true)) = _
  rw [Law.av_const,Law.mass_single]

theorem marked_old (m : ℕ) [NeZero m] (q : Law Bool) :
    (marked m q).map Prod.fst = printLaw m := by
  apply Law.ext_p
  intro x
  rw [← Law.mass_single,Law.mass_map,marked,Law.mass_map,Law.independent_mass]
  change (printLaw m).av (fun z => q.mass (fun _ => z = x)) = _
  rw [← (printLaw m).mass_single x]
  apply Law.av_congr
  intro z _
  by_cases h : z = x <;> simp [h,Law.mass,Law.av_const]

def letterRepeat (U : Finset I) (x : I → Badge m) := collision U fun i => (x i).1

omit [NeZero m] [Fintype I] [DecidableEq I] in
theorem letter_local (U : Finset I) : confined (letterRepeat (m:=m) U) U := by
  intro x y g
  exact collision_local U _ _ (fun i hi => congrArg Prod.fst (g i hi))

theorem letter_cost (m : ℕ) [NeZero m] (q : Law Bool) (U : Finset I) :
    (iid I (marked m q)).mass (letterRepeat U) ≤ (U.card:ℝ)^2*shortfall m := by
  let f := fun _ : I => (Prod.fst : Badge m → Inc m)
  have e := block_map (fun _ : I => marked m q) f
  change block (fun _ : I => (marked m q).map Prod.fst) = _ at e
  rw [marked_old] at e
  have v := collision_mass m U
  rw [iid,e,Law.mass_map] at v
  exact v

end FormalResearch.Discrete.Paths.Fan
