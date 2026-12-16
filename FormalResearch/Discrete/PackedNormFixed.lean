import FormalResearch.Discrete.PackedNormReduce

/-!
# The additive group of norm values
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K ι : Type} [Field K] [CharP K 3] [Fintype ι] {s : ℕ}

def normFixed (K : Type) [Field K] [CharP K 3] (s : ℕ) : AddSubgroup K where
  carrier := {a | a^(3^s)=a}
  zero_mem' := zero_pow (by positivity)
  add_mem' := by
    intro a b ha hb
    exact (add_pow_char_pow a b 3 s).trans (congrArg₂ (·+·) ha hb)
  neg_mem' := by
    intro a ha
    have e := add_pow_char_pow a (-a) 3 s
    rw [add_neg_cancel,zero_pow (by positivity : (3:ℕ)^s≠0),
      show a^(3^s)=a from ha] at e
    exact eq_neg_of_add_eq_zero_right e.symm

variable [Fintype K]

theorem norm_conjugate (c : Fintype.card K=3^(2*s)) (x : K) :
    x^(3^s+1) ∈ normFixed K s := by
  have w : (x^(3^s))^(3^s)=x := by
    rw [← pow_mul,← pow_add,← two_mul,← c,FiniteField.pow_card]
  change (x^(3^s+1))^(3^s)=x^(3^s+1)
  rw [pow_succ,mul_pow,w,mul_comm]

def normAtom (c : Fintype.card K=3^(2*s)) (x : K) : normFixed K s :=
  ⟨x^(3^s+1),norm_conjugate c x⟩

theorem norm_total (c : Fintype.card K=3^(2*s)) (x : ι → K) :
    ((∑ i, normAtom c (x i) : normFixed K s) : K) = ∑ i, x i^(3^s+1) := by
  have e := map_sum (normFixed K s).subtype (fun i => normAtom c (x i)) univ
  exact e

omit [Field K] [CharP K 3] in
theorem norm_product_size (c : Fintype.card K=3^(2*s)) :
    Fintype.card K - 1 = (3^s+1)*(3^s-1) := by
  rw [c,two_mul,pow_add,Nat.mul_sub,Nat.mul_one,Nat.add_mul,Nat.one_mul]
  omega

theorem norm_fixed_large (c : Fintype.card K=3^(2*s)) :
    3^s ≤ Fintype.card (normFixed K s) := by
  have d := norm_product_size c
  obtain ⟨H,y,p,v⟩ := orbit_powers (K:=K) (b:=3^s+1)
    (by rw [d];exact dvd_mul_right _ _) (Nat.le_add_left _ _)
  rw [d] at p
  have q := Nat.eq_of_mul_eq_mul_left (by positivity) p
  have z : (0:K) ∉ H := by
    intro h
    obtain ⟨u,t,w⟩ := v 0 h
    exact pow_ne_zero _ t w.symm
  have h : ∀ x ∈ insert (0:K) H, x ∈ normFixed K s := by
    intro x a
    rcases mem_insert.mp a with rfl|e
    · exact (normFixed K s).zero_mem
    obtain ⟨u,_,rfl⟩ := v _ e
    exact norm_conjugate c u
  let f := fun x : ↥(insert (0:K) H) => (⟨x.val,h x.val x.property⟩ : normFixed K s)
  have a := Fintype.card_le_of_injective f (fun _ _ e => Subtype.ext
    (congrArg (fun z : normFixed K s => (z:K)) e))
  rw [Fintype.card_coe,card_insert_of_notMem z,q] at a
  omega

end FormalResearch.Discrete.Tight.Packed
