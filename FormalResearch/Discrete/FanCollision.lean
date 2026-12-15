import FormalResearch.Discrete.FanBalanced

/-!
# Controlling repeated earlier letters

A pair collision has mass exactly 1/(2m). The event that any
letter repeats on a fixed set of s slots costs at most s²/(2m).
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem iid_slot (p : Law V) (i : I) (B : V → Prop) :
    (iid I p).mass (fun x => B (x i)) = p.mass B := by
  let A (j : I) (x : V) := j = i → B x
  have all : (fun x => B (x i)) = (fun x : I → V => ∀ j, A j (x j)) := by
    funext x
    exact propext ⟨fun h j e => e.symm ▸ h,fun h => h i rfl⟩
  rw [all,iid,block_mass,prod_eq_single i]
  · simp [A]
  · intro j _ hj
    simp [A,hj,Law.mass,Law.av_const]
  exact fun h => (h (mem_univ _)).elim

variable {m : ℕ} [NeZero m]

abbrev Inc (m : ℕ) := Letter m × Ban m

def printLaw (m : ℕ) [NeZero m] : Law (Inc m) :=
  (uniform (Letter m)).map (fun i => (i,∅))

def readLaw (m : ℕ) [NeZero m] : Law (Inc m) :=
  (balanced m).map (fun y => (0,y))

def alphabet (m : ℕ) [NeZero m] := sides (printLaw m) (readLaw m)

def allow (z : Fin 2 → Inc m) := (z 1).1 ∉ (z 0).2

theorem iid_letter (i : I) (x : Letter m) :
    (iid I (printLaw m)).mass (fun z => (z i).1 = x) = shortfall m := by
  rw [iid_slot (printLaw m) i (fun v : Inc m => v.1 = x),printLaw,Law.mass_map]
  change (uniform (Letter m)).mass (fun y => y = x) = _
  rw [Law.mass_single]
  simp [uniform,shortfall,Letter]

theorem iid_collision (m : ℕ) [NeZero m] (i j : I) (ne : i ≠ j) :
    (iid I (printLaw m)).mass (fun z => (z i).1 = (z j).1) ≤ shortfall m := by
  let μ := iid I (printLaw m)
  let A (x : Letter m) (z : I → Inc m) := (z i).1 = x ∧ (z j).1 = x
  have g (x : Letter m) : μ.mass (A x) = shortfall m * shortfall m := by
    rw [← iid_letter i x]
    conv_rhs => rhs; rw [iid_letter]
    rw [← iid_letter j x]
    exact independent_events (fun _ : I => printLaw m) {j}
      (fun z => (z i).1 = x) (fun z => (z j).1 = x)
      (by intro a b; simp [splice,ne]) (by intro a b; simp [splice])
  refine (μ.mass_le (B:=fun z => ∃ x, A x z) (fun z h => ⟨_,h,rfl⟩)).trans
    ((μ.mass_any A).trans_eq ?_)
  rw [sum_congr rfl (fun x _ => g x),sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  unfold shortfall
  push_cast
  field_simp

def collision (U : Finset I) (x : I → Inc m) :=
  ∃ ij : ↥U × ↥U, ij.1.val ≠ ij.2.val ∧ (x ij.1.val).1 = (x ij.2.val).1

omit [Fintype I] [DecidableEq I] [NeZero m] in
theorem collision_local (U : Finset I) : confined (collision (m:=m) U) U := by
  intro x y g
  unfold collision
  simp only [g _ (Subtype.property _)]

theorem collision_mass (m : ℕ) [NeZero m] (U : Finset I) :
    (iid I (printLaw m)).mass (collision U) ≤ (U.card:ℝ)^2*shortfall m := by
  let μ := iid I (printLaw m)
  let f (z : ↥U × ↥U) (x : I → Inc m) :=
    z.1.val ≠ z.2.val ∧ (x z.1.val).1 = (x z.2.val).1
  refine (μ.mass_any f).trans ?_
  have h (z : ↥U × ↥U) : μ.mass (f z) ≤ shortfall m := by
    by_cases v : z.1.val = z.2.val
    · rw [μ.mass_empty (fun x b => b.1 v)]
      exact (shortfall_pos (NeZero.pos _)).le
    · exact (μ.mass_le (fun x b => b.2)).trans (iid_collision m _ _ v)
  convert (sum_le_sum (s:=univ) (fun z _ => h z)) using 1
  simp [sq]

end FormalResearch.Discrete.Paths.Fan
