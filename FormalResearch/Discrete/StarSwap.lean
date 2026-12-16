import FormalResearch.Discrete.StarOrder

/-!
# Disjoint-support events for finite uniform arrays

Swap a prescribed set of positions across two draws. Use this to
bound the chance of a packing of k events by a kth power.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {U J A : Type} [DecidableEq U] [DecidableEq A]


def Reads (s : Finset U) (P : (U → J) → Prop) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → (P x ↔ P y)

def switch (s : Finset U) : ((U → J) × (U → J)) ≃ ((U → J) × (U → J)) where
  toFun p := (fun i => if i ∈ s then p.1 i else p.2 i,fun i => if i ∈ s then p.2 i else p.1 i)
  invFun p := (fun i => if i ∈ s then p.1 i else p.2 i,fun i => if i ∈ s then p.2 i else p.1 i)
  left_inv p := by apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [h]
  right_inv p := by apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [h]

variable [Fintype U] [Fintype J] [Nonempty J]

theorem split_test (s : Finset U) {P Q : (U → J) → Prop}
    (hp : Reads s P) (hq : ∀ x y, (∀ i ∉ s, x i = y i) → (Q x ↔ Q y)) :
    (uniform (U → J)).mass (fun x => P x ∧ Q x) =
      (uniform (U → J)).mass P * (uniform (U → J)).mass Q := by
  let u := uniform (U → J)
  let a (p : (U → J) × (U → J)) := P p.1 ∧ Q p.1
  have e : (uniform ((U → J) × (U → J))).mass a =
      (uniform ((U → J) × (U → J))).mass (fun p => P p.1 ∧ Q p.2) := by
    conv_lhs => rw [← uniform_equiv (switch s),Law.mass_map]
    unfold Law.mass
    apply Law.av_congr
    intro p _
    have eq : a (switch s p) ↔ P p.1 ∧ Q p.2 :=
      and_congr (hp _ _ fun i hi => if_pos hi) (hq _ _ fun i hi => if_neg hi)
    by_cases h : P p.1 ∧ Q p.2 <;> simp only [eq,h,↓reduceIte]
  rw [← independent_uniform,Law.independent_mass,Law.independent_mass] at e
  have v (x : U → J) : u.mass (fun y => P x ∧ Q y) = (if P x then 1 else 0)*u.mass Q := by
    by_cases h : P x <;> simp [h,Law.mass,Law.av_const]
  change u.av (fun x => u.mass (fun _ => P x ∧ Q x)) = u.av (fun x => u.mass (fun y => P x ∧ Q y)) at e
  simp_rw [v,mul_comm _ (u.mass Q)] at e
  rw [Law.av_scale] at e
  simp only [Law.mass,Law.av_const] at e
  exact e.trans (mul_comm _ _)

def Sparse (D : A → Finset U) (t : Finset A) :=
  ∀ a ∈ t, ∀ b ∈ t, a ≠ b → Disjoint (D a) (D b)

def ExistsPack (D : A → Finset U) (P : A → (U → J) → Prop)
    (s : Finset A) (n : ℕ) (x : U → J) :=
  ∃ t : Finset A, t ⊆ s ∧ t.card = n ∧ Sparse D t ∧ ∀ a ∈ t, P a x

def away (D : A → Finset U) (s : Finset A) (a : A) :=
  s.filter (fun b => Disjoint (D a) (D b))

variable {D : A → Finset U} {P : A → (U → J) → Prop} {s : Finset A} {n : ℕ}

omit [Fintype U] [Fintype J] [Nonempty J] in
theorem pack_choose {x : U → J} (h : ExistsPack D P s (n+1) x) :
    ∃ a : ↥s, P a.val x ∧ ExistsPack D P (away D s a.val) n x := by
  obtain ⟨t,sub,size,pw,all⟩ := h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < t.card by omega)
  refine ⟨⟨a,sub ha⟩,all _ ha,t.erase a,?_,by rw [card_erase_of_mem ha,size]; omega,?_,?_⟩
  · intro b hb
    obtain ⟨ne,hb⟩ := mem_erase.mp hb
    exact mem_filter.mpr ⟨sub hb,pw _ ha _ hb (Ne.symm ne)⟩
  · exact fun i hi j hj => pw _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj)
  exact fun b hb => all b (mem_of_mem_erase hb)

omit [Fintype U] [Fintype J] [Nonempty J] [DecidableEq A] in
theorem pack_away (read : ∀ a, Reads (D a) (P a)) (s : Finset A) (n : ℕ)
    (a : A) (x y : U → J) (e : ∀ i ∉ D a, x i = y i) :
    ExistsPack D P (away D s a) n x ↔ ExistsPack D P (away D s a) n y := by
  have eq (b) (h : b ∈ away D s a) : P b x ↔ P b y :=
    read b x y fun i hi => e _ fun h' => disjoint_left.mp (mem_filter.mp h).2 h' hi
  constructor
  · rintro ⟨t,sub,size,pw,all⟩
    exact ⟨t,sub,size,pw,fun b hb => (eq b (sub hb)).mp (all b hb)⟩
  rintro ⟨t,sub,size,pw,all⟩
  exact ⟨t,sub,size,pw,fun b hb => (eq b (sub hb)).mpr (all b hb)⟩

theorem pack_mass (read : ∀ a, Reads (D a) (P a)) (s : Finset A) (n : ℕ) :
    (uniform (U → J)).mass (ExistsPack D P s n) ≤
      (∑ a ∈ s, (uniform (U → J)).mass (P a)) ^ n := by
  let u := uniform (U → J)
  induction n with
  | zero => rw [pow_zero]; exact u.mass_one _
  | succ n ih =>
    let E (a : ↥s) (x : U → J) := P a.val x ∧ ExistsPack D P (away D s a.val) n x
    refine (u.mass_le (B:=fun x => ∃ a, E a x) (fun x => pack_choose)).trans
      ((u.mass_any E).trans ?_)
    rw [pow_succ',sum_mul,sum_subtype (p:=fun x => x ∈ s) s (fun x => Iff.rfl)]
    apply sum_le_sum
    intro a _
    unfold E
    rw [split_test (D a.val) (read a.val) (pack_away read s n a.val)]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ ih) (u.mass_nonneg _)
    apply Law.mass_le
    rintro x ⟨t,sub,size,pw,all⟩
    exact ⟨t,fun _ hb => (mem_filter.mp (sub hb)).1,size,pw,all⟩

end FormalResearch.Discrete.Tight.Star
