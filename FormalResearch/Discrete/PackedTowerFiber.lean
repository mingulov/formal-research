import FormalResearch.Discrete.PackedNormAll

/-!
# Tripling by Artin–Schreier fibres
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype ι]

def ternarySign : Fin 3 → Trice := ![1,0,-1]

def branch (z : K) (t : Fin 3) := z+algebraMap Trice K (ternarySign t)

omit [CharP K 3] in
theorem branch_injective (z : K) : Function.Injective (branch z) := by
  intro i j h
  exact (show Function.Injective ternarySign by decide)
    ((algebraMap Trice K).injective (add_left_cancel h))

theorem branch_eq (z : K) (t : Fin 3) : (branch z t)^3-branch z t=z^3-z := by
  rw [branch,add_pow_char _ _ 3,← map_pow,show (ternarySign t)^3=ternarySign t by
    exact ZMod.pow_card _]
  ring

omit [CharP K 3] in
theorem branch_sum (z c : K) (f : K → Trice) :
    ∑ t, f (c*branch z t)=tri c f (c*z) := by
  simp [Fin.sum_univ_succ,branch,ternarySign,tri,mul_add,sub_eq_add_neg,add_assoc]

omit [Fintype ι] in
theorem branch_inj (x y : ι → K) (p : Function.Injective x)
    (q : ∀ i, (y i)^3-y i=x i) :
    Function.Injective (fun a : ι × Fin 3 => branch (y a.1) a.2) := by
  rintro ⟨i,b⟩ ⟨j,d⟩ h
  change branch (y i) b=branch (y j) d at h
  have s : i=j := p (by rw [← q,← q,← branch_eq (y i) b,← branch_eq (y j) d,h])
  subst j
  rw [branch_injective _ h]

def fiberPower (z : K) (j : ℕ) := ∑ t, (branch z t)^j

theorem fiber_small (z : K) :
    fiberPower z 0=0 ∧ fiberPower z 1=0 ∧ fiberPower z 2= -1 := by
  have r : (3:K)=0 := by simpa using CharP.cast_eq_zero K 3
  simp only [fiberPower,Fin.sum_univ_succ,ternarySign,branch,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Finset.univ_eq_empty,Finset.sum_empty,map_one,map_neg,map_zero]
  constructor
  · linear_combination r
  constructor
  · linear_combination z*r
  linear_combination (z^2+1)*r

omit [CharP K 3] in
theorem fiber_rec' (z : K) (j : ℕ) (t : Fin 3) :
    (branch z t)^(j+3)=(branch z t)^(j+1)+((branch z t)^3-branch z t)*(branch z t)^j := by
  rw [pow_add,pow_succ _ j]
  ring

theorem fiber_rec (z : K) (j : ℕ) :
    fiberPower z (j+3)=fiberPower z (j+1)+(z^3-z)*fiberPower z j := by
  unfold fiberPower
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun t _ => by rw [fiber_rec' z j,branch_eq]

end FormalResearch.Discrete.Tight.Packed
