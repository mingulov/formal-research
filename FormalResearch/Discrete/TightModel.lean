import FormalResearch.Discrete.TightPeeling

/-!
# The transfer model for an arbitrary finite ordered relation

E indexes the allowed r-tuples, and w embeds E into the word space.
A step replaces one coordinate and leaves the hub fixed. Its fiber size
depends only on the current tuple; its expected log under a uniform
current tuple is at least log |E| − (r−1) log |V|. The choice of update
coordinate never depends on the individual hub.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V B : Type} [Fintype E] [Fintype V] [Fintype B] {r : ℕ}

theorem Law.ext_p {p q : Law E} (h : ∀ x, p.p x = q.p x) : p = q := by
  cases p
  cases q
  congr 1
  exact funext h

theorem mean_uniform [Nonempty E] (k : E → B) : (uniform E).mean k = uniform E := by
  apply Law.ext_p
  intro x
  change ((uniform E).map k).p (k x) / degree k x = _
  apply (div_eq_iff (degree_pos k x).ne').mpr
  rw [degree,cell,mul_sum]
  apply sum_congr rfl
  intro y _
  by_cases e : k y = k x
  · simp [e,uniform]
  · simp [e]

theorem uniform_degree [Nonempty E] (k : E → B) :
    log (Fintype.card E) - log (Fintype.card B) ≤
      (uniform E).av (fun x => log (degree k x)) := by
  have v := (uniform E).mean_H k
  rw [mean_uniform,Law.H_uniform] at v
  linarith only [v,((uniform E).map k).H_le]

def tied (k : E → B) (a : E × E) := (a.1,k a.2)

omit [Fintype B] in
theorem tied_cell (k : E → B) (f : E × E → ℝ) (z x : E) :
    cell (tied k) f (z,x) = cell k (fun y => f (z,y)) x := by
  rw [cell,Fintype.sum_prod_type,sum_eq_single_of_mem z (mem_univ _)]
  · simp [tied,cell]
  intro y _ h
  simp [tied,h]

omit [Fintype B] in
theorem tied_degree (k : E → B) (a : E × E) :
    degree (tied k) a = degree k a.2 := tied_cell k _ _ _

def UniformCurrent [Nonempty E] (p : Law (E × E)) : Prop :=
  ∀ f : E → ℝ, p.av (fun a => f a.2) = (uniform E).av f

theorem UniformCurrent.step [Nonempty E] {p : Law (E × E)} (h : UniformCurrent p)
    (k : E → B) : UniformCurrent (p.mean (tied k)) := by
  intro f
  rw [p.mean_av,← mean_uniform k,(uniform E).mean_av]
  refine Eq.trans ?_ (h (fun x => cell k f x / degree k x))
  apply p.av_congr
  rintro ⟨z,x⟩ _
  rw [tied_degree,tied_cell]

theorem UniformCurrent.rate [Nonempty E] {p : Law (E × E)} (h : UniformCurrent p)
    (k : E → B) : log (Fintype.card E) - log (Fintype.card B) ≤
      p.av (fun a => log (degree (tied k) a)) := by
  simp only [tied_degree]
  rw [h (fun x => log (degree k x))]
  exact uniform_degree k

abbrev Outside (i : Fin r) := ↥(Finset.univ.erase i)

def apart (w : E → Fin r → V) (i : Fin r) (x : E) : Outside i → V :=
  fun j => w x j.val

def key (w : E → Fin r → V) (i : Fin r) := tied (apart w i)

omit [Fintype E] [Fintype V] in
theorem apart_iff (w : E → Fin r → V) (i : Fin r) (x y : E) :
    apart w i x = apart w i y ↔ ∀ j, j ≠ i → w x j = w y j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j,mem_erase_of_ne_of_mem hj (mem_univ _)⟩
  intro h
  funext j
  exact h _ (mem_erase.mp j.property).1

theorem log_key_card (i : Fin r) :
    log (Fintype.card (Outside i → V)) = ((r:ℝ)-1) * log (Fintype.card V) := by
  have hr : 1 ≤ r := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  rw [Fintype.card_fun,Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,Nat.cast_pow,Real.log_pow,Nat.cast_sub hr,Nat.cast_one]

theorem stable_relation [Nonempty E] (w : E → Fin r → V) :
    Stable (key w) UniformCurrent
      (log (Fintype.card E) - ((r:ℝ)-1) * log (Fintype.card V)) (2*log (Fintype.card E)) := by
  refine ⟨fun p hp i => hp.step (apart w i),?_,?_⟩
  · intro p _
    have e := p.H_le
    rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at e
    linarith only [e]
  intro p hp i
  have e := hp.rate (apart w i)
  rwa [log_key_card i] at e

end FormalResearch.Discrete.Tight
