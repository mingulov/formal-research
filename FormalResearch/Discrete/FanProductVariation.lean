import FormalResearch.Discrete.FanOneLimit

/-!
# First variation of a finite product law

Differentiate the expectation as a polynomial of the atom
weights. Every coordinate contributes a one-slot resampling.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


def rawValue (u : V → ℝ) (G : (I → V) → ℝ) :=
  ∑ x, (∏ i, u (x i)) * G x

def coordinateResponse (w : Law V) (G : (I → V) → ℝ) (v : V) :=
  ∑ i, (iid I w).av (fun x => G (Function.update x i v))

omit [Fintype I] [Fintype V] in
def exchangeSlot (i : I) : ((I → V) × V) ≃ ((I → V) × V) where
  toFun z := (Function.update z.1 i z.2,z.1 i)
  invFun z := (Function.update z.1 i z.2,z.1 i)
  left_inv z := by simp
  right_inv z := by simp

theorem slot_exchange (w : Law V) (G : (I → V) → ℝ) (D : V → ℝ) (i : I) :
    (∑ v, D v * (iid I w).av (fun x => G (Function.update x i v))) =
      ∑ x, ((∏ j ∈ univ.erase i, w.p (x j)) * D (x i)) * G x := by
  let F (z : (I → V) × V) := D z.2 * ((iid I w).p z.1 * G (Function.update z.1 i z.2))
  have g := (Equiv.sum_comp (exchangeSlot i) F).symm
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at g
  simp only [Law.av,mul_sum]
  rw [sum_comm]
  refine Eq.trans g ?_
  apply sum_congr rfl
  intro x _
  have e (v : V) : (iid I w).p (Function.update x i v) =
      w.p v * ∏ j ∈ univ.erase i, w.p (x j) := by
    change (∏ j, w.p (Function.update x i v j)) = _
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    refine congrArg (w.p v * ·) (prod_congr rfl ?_)
    intro j hj
    simp [(mem_erase.mp hj).1]
  change (∑ v, D (x i) * ((iid I w).p (Function.update x i v) *
    G (Function.update (Function.update x i v) i (x i)))) = _
  simp only [Function.update_idem,Function.update_eq_self,e,← mul_sum,← sum_mul,w.total,one_mul]
  ring

theorem product_variation (w : Law V) (G : (I → V) → ℝ) (D : V → ℝ) :
    HasDerivAt (fun t : ℝ => rawValue (fun v => w.p v+t*D v) G)
      (∑ v, D v*coordinateResponse w G v) 0 := by
  have t (x : I → V) : HasDerivAt (fun r : ℝ => (∏ i, (w.p (x i)+r*D (x i))) * G x)
      ((∑ i, (∏ j ∈ univ.erase i, w.p (x j))*D (x i))*G x) 0 := by
    have d (i : I) : HasDerivAt (fun r : ℝ => w.p (x i)+r*D (x i)) (D (x i)) 0 := by
      simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (D (x i))).const_add (w.p (x i)))
    simpa only [zero_mul,add_zero,smul_eq_mul] using
      (HasDerivAt.fun_finsetProd (u:=univ) (fun i _ => d i)).mul_const (G x)
  refine (HasDerivAt.fun_sum (u:=univ) (fun x _ => t x)).congr_deriv ?_
  simp only [coordinateResponse,mul_sum,sum_mul]
  rw [sum_comm,sum_comm (γ:=V)]
  exact sum_congr rfl (fun i _ => (slot_exchange w G D i).symm)

end FormalResearch.Discrete.Paths.Fan
