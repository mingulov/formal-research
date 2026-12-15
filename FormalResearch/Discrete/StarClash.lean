import FormalResearch.Discrete.StarTail

/-!
# A packing of repeated directed pairs

Take any maximal family of repeats on disjoint positions. The
remaining pairs are unique among themselves. Every unremoved bad
pair therefore injects into a removed one.
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {U J A : Type} [DecidableEq U] [DecidableEq A]


abbrev Arc (U : Type) := U × U
abbrev Clash (U : Type) := Arc U × Arc U

def endpoints (e : Arc U) := ({e.1,e.2} : Finset U)
def scene (a : Clash U) := endpoints a.1 ∪ endpoints a.2
def conflicts (E : Finset (Arc U)) := (E ×ˢ E).filter fun a => a.1 ≠ a.2

def mark (x : U → J) (e : Arc U) := (x e.1,x e.2)
def repeatAt (a : Clash U) (x : U → J) := mark x a.1 = mark x a.2
def spoiled (E : Finset (Arc U)) (x : U → J) :=
  E.filter fun e => ∃ f ∈ E, e ≠ f ∧ mark x e = mark x f
def incident (E : Finset (Arc U)) (u : U) := E.filter fun e => u ∈ endpoints e

theorem repeat_reads (a : Clash U) : Reads (scene a) (repeatAt (J:=J) a) := by
  intro x y he
  have h (e : Arc U) (h : endpoints e ⊆ scene a) : mark x e = mark y e :=
    Prod.ext (he _ (h (by simp [endpoints]))) (he _ (h (by simp [endpoints])))
  rw [repeatAt,repeatAt,h a.1 subset_union_left,h a.2 subset_union_right]

theorem scene_card (a : Clash U) : (scene a).card ≤ 4 := by
  have b (e : Arc U) : (endpoints e).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  exact (card_union_le _ _).trans (Nat.add_le_add (b _) (b _))

theorem rich (D : A → Finset U) (s : Finset A) (P : A → Prop) :
    ∃ t : Finset A, t ⊆ s ∧ Sparse D t ∧ (∀ a ∈ t, P a) ∧
      ∀ a ∈ s, P a → (D a).Nonempty → ∃ b ∈ t, ¬ Disjoint (D a) (D b) := by
  let choices := s.powerset.filter fun t => Sparse D t ∧ ∀ a ∈ t, P a
  have zero : ∅ ∈ choices := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset s),by simp [Sparse]⟩
  obtain ⟨t,ht,mx⟩ := exists_max_image choices Finset.card ⟨_,zero⟩
  obtain ⟨sub,pw,all⟩ := mem_filter.mp ht
  have sub' := mem_powerset.mp sub
  refine ⟨t,sub',pw,all,?_⟩
  intro a ha hp e
  by_contra! h
  have fresh : a ∉ t := by
    intro g
    obtain ⟨v,hv⟩ := e
    exact disjoint_left.mp (h a g) hv hv
  have ok : Sparse D (insert a t) := by
    intro b hb c hc ne
    rcases mem_insert.mp hb with rfl|b'
    · rcases mem_insert.mp hc with rfl|c'
      · exact False.elim (ne rfl)
      exact h _ c'
    rcases mem_insert.mp hc with rfl|c'
    · exact (h _ b').symm
    exact pw _ b' _ c' ne
  have v := mx (insert a t) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset ha sub'),ok,fun b hb =>
      (mem_insert.mp hb).elim (fun e => e.symm ▸ hp) (all b)⟩)
  rw [card_insert_of_notMem fresh] at v
  omega

theorem touched (E : Finset (Arc U)) (D : ℕ) (degree : ∀ i, (incident E i).card ≤ D)
    (t : Finset (Clash U)) :
    ((t.biUnion scene).biUnion (incident E)).card ≤ 4*D*t.card := by
  have v := card_biUnion_le.trans
    ((t.biUnion scene).sum_le_card_nsmul (fun i => (incident E i).card) D (fun i _ => degree i))
  have w := card_biUnion_le.trans
    (t.sum_le_card_nsmul (fun a => (scene a).card) 4 (fun a _ => scene_card a))
  rw [smul_eq_mul] at w v
  exact v.trans ((Nat.mul_le_mul_right _ w).trans_eq (by ring))

theorem conflict_cover (E : Finset (Arc U)) (D : ℕ) (degree : ∀ i, (incident E i).card ≤ D)
    (x : U → J) (h : 0 < (spoiled E x).card) :
    ∃ k < (conflicts E).card, (spoiled E x).card ≤ 8*D*(k+1) ∧
      ExistsPack scene repeatAt (conflicts E) (k+1) x := by
  obtain ⟨t,sub,pw,all,mx⟩ := rich scene (conflicts E) (fun a => repeatAt a x)
  let R := (t.biUnion scene).biUnion (incident E)
  have unique (a b : Arc U) (ha : a ∈ E) (hb : b ∈ E)
      (na : a ∉ R) (nb : b ∉ R) (eq : mark x a = mark x b) : a = b := by
    by_contra v
    have a1 : (a,b) ∈ conflicts E := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,v⟩
    obtain ⟨w,hw,nd⟩ := mx (a,b) a1 eq ⟨a.1,by simp [scene,endpoints]⟩
    rw [disjoint_left] at nd
    push Not at nd
    obtain ⟨i,hi,hi'⟩ := nd
    have e : i ∈ t.biUnion scene := mem_biUnion.mpr ⟨w,hw,hi'⟩
    rcases mem_union.mp hi with a'|b'
    · exact na (mem_biUnion.mpr ⟨i,e,mem_filter.mpr ⟨ha,a'⟩⟩)
    exact nb (mem_biUnion.mpr ⟨i,e,mem_filter.mpr ⟨hb,b'⟩⟩)
  let rest := spoiled E x \ R
  have inRest (a) (ha : a ∈ rest) : a ∈ E ∧ a ∉ R :=
    ⟨(mem_filter.mp (mem_sdiff.mp ha).1).1,(mem_sdiff.mp ha).2⟩
  have inj : Set.InjOn (mark x) (↑rest) := fun a ha b hb =>
    unique a b (inRest a ha).1 (inRest b hb).1 (inRest a ha).2 (inRest b hb).2
  have image : rest.image (mark x) ⊆ R.image (mark x) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    obtain ⟨ea,b,eb,ne,he⟩ := mem_filter.mp (mem_sdiff.mp ha).1
    exact mem_image.mpr ⟨b,by_contra (fun bad => ne
      (unique a b ea eb (inRest a ha).2 bad he)),he.symm⟩
  have size := (card_image_of_injOn inj).symm.trans_le ((card_le_card image).trans card_image_le)
  have c : (spoiled E x).card ≤ 8*D*t.card := by
    have g : spoiled E x ⊆ rest ∪ R := by
      intro a ha
      by_cases e : a ∈ R
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨ha,e⟩)
    have q : R.card ≤ 4*D*t.card := touched E D degree t
    refine (card_le_card g).trans ((card_union_le _ _).trans ?_)
    exact (Nat.add_le_add (size.trans q) q).trans_eq (by ring)
  have ne : 0 < t.card := by
    by_contra! e
    rw [show t.card = 0 by omega,mul_zero] at c
    omega
  have le := card_le_card sub
  refine ⟨t.card-1,by omega,?_,?_⟩ <;> rw [Nat.sub_add_cancel ne]
  · exact c
  exact ⟨t,sub,rfl,pw,all⟩

end FormalResearch.Discrete.Tight.Star
