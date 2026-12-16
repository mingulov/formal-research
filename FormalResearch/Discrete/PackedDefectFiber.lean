import FormalResearch.Discrete.PackedDefectCount

/-!
# Uniform additive fibers and the twofold slope cover
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Fintype V] {a : Trice}

theorem defect_affine_count (f : V → Trice) (u : V) (t : a≠0)
    (h : ∀ x, f (x+u)=f x+a) :
    3 * ∑ x, (if f x=0 then (1:ℕ) else 0) = Fintype.card V := by
  let g (x : V) := if f x=0 then (1:ℕ) else 0
  have d (x : V) : g x + g (x+u) + g (x+u+u)=1 := by
    unfold g
    simp only [h]
    exact (show ∀ b c : Trice, c≠0 →
      (if b=0 then (1:ℕ) else 0)+(if b+c=0 then 1 else 0)+
      (if b+c+c=0 then 1 else 0)=1 by decide) _ _ t
  have w (j : V → ℕ) : ∑ x, j (x+u)=∑ x, j x := Equiv.sum_comp (Equiv.addRight u) j
  have e := sum_congr (s₁:=univ) rfl (fun x _ => d x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
  have m : ∑ x, g (x+u+u)=∑ x, g x := (w (fun x => g (x+u))).trans (w g)
  rw [m,w g] at e
  change 3 * ∑ x, g x = _
  rw [show ∀ n : ℕ, 3*n=n+n+n by intro;omega]
  exact e

variable {K : Type} [Field K] [CharP K 3]

def defectRoot (a : DefectSlope K) : normFixed K 2 :=
  ⟨-a.val^2,by
    change (-(a.val^2))^9= -(a.val^2)
    calc
      _ = -(a.val^16*a.val^2) := by ring
      _ = _ := by rw [a.property,one_mul]⟩

theorem defect_root_nonzero (a : DefectSlope K) : defectRoot a≠0 := by
  intro h
  have t : -(a.val^2)=0 := congrArg Subtype.val h
  have g : a.val ≠ 0 := by intro v;have b:=a.property;simp [v] at b
  exact neg_ne_zero.mpr (pow_ne_zero _ g) t

theorem defect_root_fiber (S : Finset (DefectSlope K)) (y : normFixed K 2) :
    #{a ∈ S | defectRoot a = y} ≤ 2 := by
  by_cases t : ∃ a : DefectSlope K, defectRoot a=y
  · obtain ⟨a,rfl⟩ := t
    let b : DefectSlope K := ⟨-a.val,by
      rw [show (-a.val)^16=a.val^16 by ring,a.property]⟩
    calc
      _ ≤ #({a,b} : Finset (DefectSlope K)) := by
        apply card_le_card
        intro c h
        have p : -(c.val^2)= -(a.val^2) := congrArg Subtype.val (mem_filter.mp h).2
        rw [mem_insert,mem_singleton]
        exact (sq_eq_sq_iff_eq_or_eq_neg.mp (neg_injective p)).imp
          (fun e => Subtype.ext e) (fun e => Subtype.ext e)
      _ ≤ 2 := by exact (card_insert_le _ _).trans (by simp)
  push Not at t
  simp [t]

end FormalResearch.Discrete.Tight.Packed
