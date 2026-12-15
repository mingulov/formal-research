import FormalResearch.Quantum.PetzSwap

/-!
# Symmetric down-arrow minimizers for the Petz transfer

Re-exhibit the two qubit models with their swapping involutions.
This extra certificate is needed to preserve each prior exactly.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Petz
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


open FormalResearch.Quantum.Renyi.Lower

variable {H G : ℝ}

theorem symm_bsc_four (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), State P Q ∧ Swaps P Q ∧ entropy 4 (cq P Q) = H ∧
      ClassicalShape P Q := by
  obtain ⟨l,r,h⟩ := bin_inv a b
  have t := bsc_fair l r
  exact ⟨_,_,⟨t.hp,t.hq,t.tr⟩,flip_swap _,(bsc_model l r).1.trans h,
    (bsc_model l r).2⟩

theorem symm_psc_four (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), State P Q ∧ Swaps P Q ∧ entropy 4 (cq P Q) = H ∧
      DualShape P Q := by
  obtain ⟨l,r,h⟩ := bin_inv (sub_nonneg.mpr b) (sub_le_self (log 2) a)
  obtain ⟨_,_,norm⟩ := amps l r
  have t := psc_fair norm
  exact ⟨_,_,⟨t.hp,t.hq,t.tr⟩,pure_swap_four _ _,(psc_model l r).1.trans (by rw [h]; ring),
    (psc_model l r).2⟩

theorem symm_four (ha : 0 ≤ H) (hb : H ≤ log 2) (ga : 0 ≤ G) (gb : G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 2), State P Q ∧ State R S ∧ Swaps P Q ∧ Swaps R S ∧
      entropy 4 (cq P Q) = H ∧ entropy 4 (cq R S) = G ∧
      Exact H G (entropy 4 (cq (xorZero P Q R S) (xorOne P Q R S))) := by
  rcases le_total (H+G) (log 2) with l|l
  · obtain ⟨P,Q,u,p,a,c⟩ := symm_bsc_four ha hb
    obtain ⟨R,S,v,r,b,d⟩ := symm_bsc_four ga gb
    refine ⟨P,Q,R,S,u,v,p,r,a,b,?_⟩
    have t := matrix_rigidity u.left u.right u.norm v.left v.right v.norm
    dsimp only at t
    rw [a,b] at t
    exact t.mpr (Or.inr (Or.inr (Or.inl ⟨l,c,d⟩)))
  · obtain ⟨P,Q,u,p,a,c⟩ := symm_psc_four ha hb
    obtain ⟨R,S,v,r,b,d⟩ := symm_psc_four ga gb
    refine ⟨P,Q,R,S,u,v,p,r,a,b,?_⟩
    have t := matrix_rigidity u.left u.right u.norm v.left v.right v.norm
    dsimp only at t
    rw [a,b] at t
    exact t.mpr (Or.inr (Or.inr (Or.inr ⟨l,c,d⟩)))

theorem symm_bsc_five (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), State P Q ∧ Swaps P Q ∧ entropy 5 (cq P Q) = H ∧
      Five.ClassicalShape P Q := by
  obtain ⟨l,r,h⟩ := Five.bin_inv a b
  have t := bsc_fair l r
  exact ⟨_,_,⟨t.hp,t.hq,t.tr⟩,flip_swap _,(Five.bsc_model l r).1.trans h,
    (Five.bsc_model l r).2⟩

theorem symm_psc_five (a : 0 ≤ H) (b : H ≤ log 2) :
    ∃ P Q : Sq (Fin 2), State P Q ∧ Swaps P Q ∧ entropy 5 (cq P Q) = H ∧
      Five.DualShape P Q := by
  obtain ⟨l,r,h⟩ := Five.bin_inv (sub_nonneg.mpr b) (sub_le_self (log 2) a)
  obtain ⟨al,ar,norm⟩ := Five.amps l r
  have t := Five.psc_fair al ar norm
  exact ⟨_,_,⟨t.hp,t.hq,t.tr⟩,pure_swap_five _ _,(Five.psc_model l r).1.trans (by rw [h]; ring),
    (Five.psc_model l r).2⟩

theorem symm_five (ha : 0 ≤ H) (hb : H ≤ log 2) (ga : 0 ≤ G) (gb : G ≤ log 2) :
    ∃ P Q R S : Sq (Fin 2), State P Q ∧ State R S ∧ Swaps P Q ∧ Swaps R S ∧
      entropy 5 (cq P Q) = H ∧ entropy 5 (cq R S) = G ∧
      Five.Exact H G (entropy 5 (cq (xorZero P Q R S) (xorOne P Q R S))) := by
  rcases le_total (H+G) (log 2) with l|l
  · obtain ⟨P,Q,u,p,a,c⟩ := symm_bsc_five ha hb
    obtain ⟨R,S,v,r,b,d⟩ := symm_bsc_five ga gb
    refine ⟨P,Q,R,S,u,v,p,r,a,b,?_⟩
    have t := Five.matrix_rigidity u.left u.right u.norm v.left v.right v.norm
    dsimp only at t
    rw [a,b] at t
    exact t.mpr (Or.inr (Or.inr (Or.inl ⟨l,c,d⟩)))
  · obtain ⟨P,Q,u,p,a,c⟩ := symm_psc_five ha hb
    obtain ⟨R,S,v,r,b,d⟩ := symm_psc_five ga gb
    refine ⟨P,Q,R,S,u,v,p,r,a,b,?_⟩
    have t := Five.matrix_rigidity u.left u.right u.norm v.left v.right v.norm
    dsimp only at t
    rw [a,b] at t
    exact t.mpr (Or.inr (Or.inr (Or.inr ⟨l,c,d⟩)))


end FormalResearch.Quantum.Renyi.Petz
