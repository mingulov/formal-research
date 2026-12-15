import FormalResearch.Discrete.FanJointDecode

/-!
# A fixed support for a prescribed set of degree tests

The target prior can depend on the input instance but cannot change
between tested degrees. The Boolean support is fixed in advance.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}
variable {i j : V} {s t a b : ℝ}
variable {S : Finset ℕ} {m : ℕ}

def JointUniversal (R : (Fin 2 → V) → Prop) (S : Finset ℕ) :=
  ∀ {U : Type} [Fintype U] {w : Fin 2 → Law U} {G : (Fin 2 → U) → Prop},
    Fintype.card U ≤ 2 → 0 < Paths.density w G → Paths.density w G < 1 →
    ∃ p : Fin 2 → Law V, 0 < Paths.density p R ∧ Paths.density p R < 1 ∧
      ∀ j ∈ S, ∀ C, Atomic (starCopies 1 j) p R C ↔ Atomic (starCopies 1 j) w G C

theorem joint_test_pair (g : ∀ j ∈ S, 2 ≤ j) (t : S.card ≤ 2) :
    ∃ d k, 2 ≤ d ∧ d < k ∧ ∀ j ∈ S, j = d ∨ j = k := by
  rcases S.eq_empty_or_nonempty with h|h
  · exact ⟨2,3,le_rfl,by decide,by simp [h]⟩
  let d := S.min' h
  let k := S.max' h
  have a : d ∈ S := S.min'_mem h
  have b : k ∈ S := S.max'_mem h
  have w : d ≤ k := S.min'_le k b
  rcases w.eq_or_lt with l|l
  · refine ⟨d,d+1,g _ a,by omega,?_⟩
    intro j hj
    exact Or.inl (le_antisymm ((S.le_max' j hj).trans_eq l.symm) (S.min'_le _ hj))
  refine ⟨d,k,g _ a,l,?_⟩
  intro j hj
  by_contra! r
  exact t.not_gt (two_lt_card_iff.mpr ⟨j,d,k,hj,a,b,r.1,r.2,l.ne⟩)

theorem joint_test_triple (t : 2 < S.card) :
    ∃ d k m, d ∈ S ∧ k ∈ S ∧ m ∈ S ∧ d < k ∧ k < m := by
  have h := card_pos.mp (by omega : 0 < S.card)
  let d := S.min' h
  let m := S.max' h
  obtain ⟨k,b,r⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (card_le_two (a:=d) (b:=m)) t)
  simp only [mem_insert,mem_singleton,not_or] at r
  exact ⟨d,k,m,S.min'_mem h,b,S.max'_mem h,
    (S.min'_le _ b).lt_of_ne (Ne.symm r.1),(S.le_max' _ b).lt_of_ne r.2⟩

theorem joint_two_tests (g : ∀ j ∈ S, 2 ≤ j) (t : S.card ≤ 2) :
    JointUniversal duoEquality S := by
  obtain ⟨d,k,h,b,f⟩ := joint_test_pair g t
  intro U _ w G c n l
  obtain ⟨a,r,u,y⟩ := joint_replacement h b n l rfl c
  exact ⟨a,r,u,fun j hj => y j (f _ hj)⟩

theorem joint_tests_force (h : JointUniversal R S) (t : Fintype.card V ≤ 2)
    (hd : 2 ≤ d) (hk : d < k) (hm : k < m) (i : d ∈ S) (j : k ∈ S) (w : m ∈ S)
    (s : JointSignal a b q) (z : a+b*q^2 < 1) :
    (¬JointFull R → b = 1) ∧ (JointFull R → b = 1 → q ≤ 1-a^2) := by
  let f (r : ℕ) := min 1 (a+b*q^r)
  have f₀ := (joint_trace_iff f).mpr (Or.inr ⟨a,b,q,s,fun _ _ => rfl⟩)
  obtain ⟨U,_,p,G,c,n,l,g⟩ := f₀
  obtain ⟨p',n',l',e⟩ := h c n l
  have y (r : ℕ) (u : r ∈ S) (hr : 2 ≤ r) : starMass r p' R = a+b*q^r := by
    have v : pointPrice (starCopies 1 r) p' R = pointPrice (starCopies 1 r) p G := by
      unfold pointPrice
      congr 1
      ext C
      exact e _ u C
    rw [(single_price hr n' l' rfl).2.1,(single_price hr n l rfl).2.1,inv_inj,g _ hr] at v
    exact v.trans (min_eq_right ((add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one s.pos.le s.small.le hr) s.scale.le)
      _).trans z.le))
  have a₀ := (y _ i hd).trans_lt ((add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one s.pos.le s.small.le hd) s.scale.le) _).trans_lt z)
  refine (joint_decode hd hk hm n' l' rfl t a₀ s ?_).2
  rintro r (rfl|rfl|rfl)
  · exact y _ i hd
  · exact y _ j (by omega)
  exact y _ w (by omega)

end FormalResearch.Discrete.Paths.Fan
