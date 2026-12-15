import FormalResearch.Quantum.LowerSixDualExact
import FormalResearch.Quantum.LowerSixPSC
import FormalResearch.Quantum.LowerSixSharp

/-!
# The exact pure-input minimum and the two-class union

Every fair pure pair attains the complementary branch everywhere.
In the union of the two comparison classes the original two branches
are simultaneously optimal, with both constructions at the seam.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


theorem pure_exact (u : Fair P Q) (v : Fair R S) (a : PureState P)
    (b : PureState Q) (c : PureState R) (d : PureState S) :
    output (half P) (half Q) (half R) (half S) =
      pscBound (entropy 6 (cq (half P) (half Q))) (entropy 6 (cq (half R) (half S))) := by
  exact (dual_matrix_rigidity u.hp u.hq u.tr v.hp v.hq v.tr
    (Or.inl (pure_reflects u.left u.right a b u.lt u.rt))).mpr
      (Or.inr (Or.inr ⟨pure_shape u.left u.right a b u.lt u.rt,
        pure_shape v.left v.right c d v.lt v.rt⟩))

theorem hgt_V5_six_pure_minimum {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 2), Fair P Q ∧ Fair R S ∧ PureState P ∧ PureState Q ∧ PureState R ∧ PureState S ∧
      entropy 6 (cq (half P) (half Q)) = H ∧ entropy 6 (cq (half R) (half S)) = G ∧
      output (half P) (half Q) (half R) (half S) = pscBound H G ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (A B : Sq ι) (C D : Sq κ), A.PosSemidef → B.PosSemidef → (A+B).trace = 1 →
        C.PosSemidef → D.PosSemidef → (C+D).trace = 1 →
        (Reflects A B ∨ Reflects C D) →
        entropy 6 (cq A B) = H → entropy 6 (cq C D) = G →
        output (half P) (half Q) (half R) (half S) ≤ output A B C D := by
  obtain ⟨P,Q,u,p,q,a⟩ := psc_exists ha hb
  obtain ⟨R,S,v,r,s,b⟩ := psc_exists ga gb
  have z := pure_exact u v p q r s
  rw [a,b] at z
  refine ⟨P,Q,R,S,u,v,p,q,r,s,a,b,z,?_⟩
  intro ι κ _ _ _ _ A B C D hp hq tp hr hs tr comm h g
  rw [z,← h,← g]
  exact reflected_entropy hp hq tp hr hs tr comm

def OneClassicalSide (P Q : Sq ι) (R S : Sq κ) :=
  (Commute P Q ∨ Commute R S) ∨ (Reflects P Q ∨ Reflects R S)

theorem union_bound (hp : P.PosSemidef) (hq : Q.PosSemidef) (tp : (P+Q).trace = 1)
    (hr : R.PosSemidef) (hs : S.PosSemidef) (tr : (R+S).trace = 1)
    (comm : OneClassicalSide P Q R S) :
    Statement (entropy 6 (cq P Q)) (entropy 6 (cq R S)) (output P Q R S) := by
  exact comm.elim (arbitrary_priors hp hq tp hr hs tr) (arbitrary_reflected hp hq tp hr hs tr)

theorem seam {H G : ℝ} (a : H+G = log 2) :
    bin (conv (inv H) (inv G)) = pscBound H G := by
  rw [pscBound,show log 2-H = G by linarith,show log 2-G = H by linarith,
    sub_eq_zero.mpr a,zero_add]
  congr 1
  unfold conv
  ring

theorem hgt_V5_six_union_minimum {H G : ℝ} (ha : 0 ≤ H) (hb : H ≤ log 2)
    (ga : 0 ≤ G) (gb : G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 2), Fair P Q ∧ Fair R S ∧
      OneClassicalSide (half P) (half Q) (half R) (half S) ∧
      entropy 6 (cq (half P) (half Q)) = H ∧ entropy 6 (cq (half R) (half S)) = G ∧
      (H+G ≤ log 2 → output (half P) (half Q) (half R) (half S) = bin (conv (inv H) (inv G))) ∧
      (log 2 ≤ H+G → output (half P) (half Q) (half R) (half S) = pscBound H G) ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
        (A B : Sq ι) (C D : Sq κ), A.PosSemidef → B.PosSemidef → (A+B).trace = 1 →
        C.PosSemidef → D.PosSemidef → (C+D).trace = 1 →
        OneClassicalSide A B C D →
        entropy 6 (cq A B) = H → entropy 6 (cq C D) = G →
        output (half P) (half Q) (half R) (half S) ≤ output A B C D := by
  rcases le_total (H+G) (log 2) with cut|cut
  · obtain ⟨P,Q,R,S,u,v,p,_,a,b,z,_⟩ := hgt_V5_six_mixed_minimum ha hb ga gb
    refine ⟨P,Q,R,S,u,v,Or.inl (Or.inl ((p.smul_left _).smul_right _)),a,b,
      fun _ => z,fun other => z.trans (seam (le_antisymm cut other)),?_⟩
    intro ι κ _ _ _ _ A B C D hp hq tp hr hs tr comm h g
    have e := union_bound hp hq tp hr hs tr comm
    rw [h,g] at e
    rw [z]
    exact e.1 cut
  · obtain ⟨P,Q,R,S,u,v,p,q,_,_,a,b,z,_⟩ := hgt_V5_six_pure_minimum ha hb ga gb
    refine ⟨P,Q,R,S,u,v,Or.inr (Or.inl (pure_reflects u.left u.right p q u.lt u.rt)),a,b,
      fun other => z.trans (seam (le_antisymm other cut)).symm,fun _ => z,?_⟩
    intro ι κ _ _ _ _ A B C D hp hq tp hr hs tr comm h g
    have e := union_bound hp hq tp hr hs tr comm
    rw [h,g] at e
    rw [z]
    exact e.2 cut


end FormalResearch.Quantum.Renyi.Lower.Six
