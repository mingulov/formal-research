import FormalResearch.Discrete.FanAllRows

/-!
# Normalizing the offer matrix

The active row is repeated temporarily on all earlier sites. This
is not the final law: independent inactive sites are restored later.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


def rawJoint (n : ∀ v x, 0 ≤ m v x) (t : 0 < M) (e : ∑ v, ∑ x, m v x = M) :
    Law (V × (I → V)) :=
  ⟨fun z => m z.1 z.2 / M,fun z => div_nonneg (n z.1 z.2) t.le,by
    rw [Fintype.sum_prod_type]
    simp only [← sum_div,e,div_self t.ne']⟩

def spreadRow (z : V × (I → V)) : Assignment 2 I V := sides (fun _ => z.1) z.2

theorem rawJoint_pin (n : ∀ v x, 0 ≤ m v x) (t : 0 < M) (e : ∑ v, ∑ x, m v x = M)
    (T : Scope 2 I) (a : Assignment 2 I V) :
    M * ((rawJoint n t e).map spreadRow).mass (pin T a) =
      ∑ v, if onSet (T 1) (a 1) (fun _ => v) then rawPin (m v) (T 0) (a 0) else 0 := by
  rw [Law.mass_map,Law.mass,Law.av,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  by_cases z : onSet (T 1) (a 1) (fun _ => v)
  · rw [if_pos z,rawPin]
    apply sum_congr rfl
    intro x _
    simp only [rawJoint,spreadRow,pin_pair,z,true_and,← mul_assoc,mul_div_cancel₀ _ t.ne']
  · rw [if_neg z]
    apply sum_eq_zero
    intro x _
    simp [spreadRow,pin_pair,z]

theorem active_row (r : Rectangle D {i} J) (hp : 0 < P) (wp : 0 < W)
    (h : Prepaid (p 0) (fun v y => hit R y v) J P W (p 1).p) :
    ∃ ν : Law (Assignment 2 I V),
      (∀ z, 0 < ν.p z → fits D R z) ∧
      ∀ T : Scope 2 I, T 1 ⊆ {i} → T 0 ⊆ J → ∀ a,
        P^Paths.price (paths D) T * ν.mass (pin T a) ≤ W⁻¹ * (Paths.prior p).mass (pin T a) := by
  obtain ⟨m,n,f,w,b⟩ := h
  rw [← sum_mul,Law.total,one_mul] at w
  have t := wp.trans_le w
  let μ := rawJoint n t rfl
  let ν := μ.map spreadRow
  refine ⟨ν,?_,?_⟩
  · intro z hz
    obtain ⟨⟨v,x⟩,g,rfl⟩ := μ.preimage_pos spreadRow z hz
    have q : 0 < m v x := (div_pos_iff_of_pos_right t).mp g
    rw [← scan_parents]
    intro a j e
    rw [r.2.2] at e
    split at e
    · rename_i gj
      exact f _ _ q j gj
    · simp at e
  intro T hl hr a
  obtain ⟨l,u⟩ := b (T 0) hr (a 0)
  rw [Law.total,one_mul] at l
  rw [le_inv_mul_iff₀ wp]
  refine (mul_le_mul_of_nonneg_right w (mul_nonneg (pow_nonneg hp.le _)
    (Law.mass_nonneg _ _))).trans ?_
  rw [mul_left_comm,rawJoint_pin n t rfl,Paths.price,Fin.sum_univ_two,rect_right r,rect_left r,
    card_singleton,one_mul,inter_eq_left.mpr hl,inter_eq_left.mpr hr,pin_mass,Fin.prod_univ_two]
  rcases subset_singleton_iff.mp hl with v|v
  · simp only [v,onSet,notMem_empty,false_implies,implies_true,ite_true,prod_empty,
      card_empty,add_zero,mul_one]
    exact l
  · have k (z : V) : onSet {i} (a 1) (fun _ => z) ↔ z = a 1 i := by
      simp [onSet]
    simp only [k,v,card_singleton,sum_ite_eq',mem_univ,ite_true,prod_singleton]
    rw [mul_comm _ ((p 1).p _)]
    exact u _
end FormalResearch.Discrete.Paths.Fan
