import FormalResearch.Discrete.TightCloning
import FormalResearch.Discrete.TightModel

/-!
# The closing coupling

A pair is compatible if every coordinatewise mixture is allowed.
Initially use two identical copies of a uniform edge. Split one more
coordinate by a conditionally independent duplication. The complete
pair of old samples can be recovered from the new endpoints on the
support, so the exact entropy calculation involves no loss of labels.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V : Type} [Fintype E] [Fintype V] {r : ℕ} {w : E → Fin r → V}
variable {s : Finset (Fin r)} {i : Fin r} {p : Law (E × E)}

def Compatible (w : E → Fin r → V) (x y : E) : Prop :=
  ∀ mask : Fin r → Bool, ∃ z, ∀ j, w z j = if mask j then w y j else w x j

def Synced (w : E → Fin r → V) (s : Finset (Fin r)) (x : E × E) : Prop :=
  Compatible w x.1 x.2 ∧ ∀ j ∉ s, w x.1 j = w x.2 j

def commonKey (w : E → Fin r → V) (s : Finset (Fin r)) (i : Fin r) (x : E × E) :=
  (apart w i x.1, fun j : ↥s => w x.2 j.val)

def graft (x : (E × E) × (E × E)) := (x.1.1,x.2.2)

omit [Fintype E] [Fintype V] in
theorem aligned {x y : E × E} (hx : Synced w s x) (hy : Synced w s y)
    (e : commonKey w s i x = commonKey w s i y) (j : Fin r) (hj : j ≠ i) :
    w x.1 j = w y.1 j ∧ w x.2 j = w y.2 j := by
  have a := (apart_iff w i x.1 y.1).mp (congrArg Prod.fst e) j hj
  refine ⟨a,?_⟩
  by_cases u : j ∈ s
  · exact congrFun (congrArg Prod.snd e) ⟨j,u⟩
  · rw [← hx.2 _ u,← hy.2 _ u,a]

omit [Fintype E] [Fintype V] in
theorem graft_synced {x y : E × E} (hx : Synced w s x) (hy : Synced w s y)
    (e : commonKey w s i x = commonKey w s i y) :
    Synced w (insert i s) (x.1,y.2) := by
  constructor
  · intro mask
    by_cases h : mask i = true
    · obtain ⟨z,hz⟩ := hy.1 mask
      refine ⟨z,fun j => ?_⟩
      change w z j = if mask j then w y.2 j else w x.1 j
      by_cases ji : j = i
      · simp [ji,h,hz]
      rw [hz,(aligned hx hy e j ji).1]
    obtain ⟨z,hz⟩ := hx.1 mask
    refine ⟨z,fun j => ?_⟩
    change w z j = if mask j then w y.2 j else w x.1 j
    by_cases ji : j = i
    · simp [ji,h,hz]
    rw [hz,(aligned hx hy e j ji).2]
  · intro j hj
    have a : j ≠ i := fun e => hj (mem_insert.mpr (Or.inl e))
    have b : j ∉ s := fun u => hj (mem_insert.mpr (Or.inr u))
    exact (aligned hx hy e j a).1.trans (hy.2 _ b)

omit [Fintype E] [Fintype V] in
theorem graft_injective (hw : Function.Injective w) (hi : i ∉ s) {x y a b : E × E}
    (hx : Synced w s x) (hy : Synced w s y) (ha : Synced w s a) (hb : Synced w s b)
    (e : commonKey w s i x = commonKey w s i y)
    (f : commonKey w s i a = commonKey w s i b) (h : graft (x,y) = graft (a,b)) :
    (x,y) = (a,b) := by
  have l := congrArg Prod.fst h
  have u := congrArg Prod.snd h
  change x.1 = a.1 at l
  change y.2 = b.2 at u
  refine Prod.ext (Prod.ext l (hw ?_)) (Prod.ext (hw ?_) u)
  · change w x.2 = w a.2
    funext j
    by_cases ji : j = i
    · rw [ji,← hx.2 _ hi,← ha.2 _ hi,l]
    rw [(aligned hx hy e j ji).2,(aligned ha hb f j ji).2,u]
  · change w y.1 = w b.1
    funext j
    by_cases ji : j = i
    · rw [ji,hy.2 _ hi,hb.2 _ hi,u]
    rw [← (aligned hx hy e j ji).1,← (aligned ha hb f j ji).1,l]

def duplicate (w : E → Fin r → V) (s : Finset (Fin r)) (i : Fin r)
    (p : Law (E × E)) := (p.clone (commonKey w s i)).map graft

def UniformHub [Nonempty E] (p : Law (E × E)) : Prop :=
  ∀ f : E → ℝ, p.av (fun a => f a.1) = (uniform E).av f

theorem duplicate_hub [Nonempty E] (h : UniformHub p) :
    UniformHub (duplicate w s i p) := by
  intro f
  rw [duplicate,Law.av_map]
  exact (p.clone_first (commonKey w s i) (fun x => f x.1)).trans (h f)

theorem duplicate_uniform [Nonempty E] (h : UniformCurrent p) :
    UniformCurrent (duplicate w s i p) := by
  intro f
  rw [duplicate,Law.av_map]
  exact (p.clone_second (commonKey w s i) (fun x => f x.2)).trans (h f)

theorem duplicate_synced (g : ∀ x, 0 < p.p x → Synced w s x) (z : E × E)
    (h : 0 < (duplicate w s i p).p z) : Synced w (insert i s) z := by
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := (p.clone (commonKey w s i)).preimage_pos graft z h
  obtain ⟨e,hx,hy⟩ := p.clone_support _ x y hp
  exact graft_synced (g _ hx) (g _ hy) e

theorem duplicate_entropy [Nonempty V] (hw : Function.Injective w) (hi : i ∉ s)
    (g : ∀ x, 0 < p.p x → Synced w s x) :
    2*p.H - (((r:ℝ)-1) + s.card) * log (Fintype.card V) ≤ (duplicate w s i p).H := by
  have e : (duplicate w s i p).H = (p.clone (commonKey w s i)).H := by
    apply Law.H_map_injective
    rintro ⟨x,y⟩ ⟨a,b⟩ hx ha h
    obtain ⟨u,hx',hy⟩ := p.clone_support _ x y hx
    obtain ⟨v,ha',hb⟩ := p.clone_support _ a b ha
    exact graft_injective hw hi (g _ hx') (g _ hy) (g _ ha') (g _ hb) u v h
  have v := (p.map (commonKey w s i)).H_le
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    log_key_card i,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,Real.log_pow] at v
  rw [e,Law.H_clone]
  linarith only [v]

theorem partial_cube [Nonempty E] [Nonempty V] (hw : Function.Injective w)
    (s : Finset (Fin r)) :
    ∃ p : Law (E × E), UniformCurrent p ∧ UniformHub p ∧
      (∀ x, 0 < p.p x → Synced w s x) ∧
      ((r:ℝ)+s.card) * log (Fintype.card V) -
        2^s.card * (r*log (Fintype.card V) - log (Fintype.card E)) ≤ p.H := by
  induction s using Finset.induction_on with
  | empty =>
    let g : E → E × E := fun x => (x,x)
    refine ⟨(uniform E).map g,?_,?_,?_,?_⟩
    · intro f
      rw [Law.av_map]
    · intro f
      rw [Law.av_map]
    · intro x hx
      obtain ⟨z,_,rfl⟩ := (uniform E).preimage_pos g _ hx
      exact ⟨fun _ => ⟨z,fun j => by simp [g]⟩,fun _ _ => rfl⟩
    · rw [Law.H_map_injective _ _ (fun x y _ _ h => congrArg Prod.fst h),Law.H_uniform,
        card_empty,Nat.cast_zero,pow_zero]
      linarith
  | @insert i s hi ih =>
    obtain ⟨p,hp,hh,g,e⟩ := ih
    refine ⟨duplicate w s i p,duplicate_uniform hp,duplicate_hub hh,duplicate_synced g,?_⟩
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,pow_succ]
    linarith only [e,duplicate_entropy hw hi g]

theorem cube [Nonempty E] [Nonempty V] (hw : Function.Injective w) :
    ∃ p : Law (E × E), UniformCurrent p ∧ (∀ x, 0 < p.p x → Compatible w x.1 x.2) ∧
      2*r*log (Fintype.card V) -
        2^r * (r*log (Fintype.card V) - log (Fintype.card E)) ≤ p.H := by
  obtain ⟨p,hp,_,h,e⟩ := partial_cube hw univ
  rw [card_univ,Fintype.card_fin] at e
  exact ⟨p,hp,fun x hx => (h x hx).1,by linarith only [e]⟩

end FormalResearch.Discrete.Tight
