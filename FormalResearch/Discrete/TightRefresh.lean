import FormalResearch.Discrete.TightScreens

/-!
# Recover two true entropy gains from an interior cube

Before the refreshes, the two endpoints agree on i and j, so dropping
hub j loses no entropy. After filling that coordinate uniformly in the
relation, the endpoints still agree at i, allowing a second lossless
deletion before filling current i. This costs no mixing assumption.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V : Type} [Fintype E] {r : ℕ} {w : E → Fin r → V}
variable {i j : Fin r} {p : Law (E × E)}

theorem hub_degree (w : E → Fin r → V) (j : Fin r) (a : E × E) :
    degree (hubKey w j) a = degree (apart w j) a.1 := by
  rw [degree,cell,Fintype.sum_prod_type,sum_comm,sum_eq_single_of_mem a.2 (mem_univ _)]
  · simp [hubKey,degree,cell]
  intro y _ h
  simp [hubKey,h]

theorem UniformCurrent.hub [Fintype V] [Nonempty E] (hp : UniformCurrent p) :
    UniformCurrent (p.mean (hubKey w j)) := by
  intro f
  refine Eq.trans ?_ (hp f)
  exact p.mean_fixed _ _ (fun _ _ h => congrArg f (congrArg Prod.fst h))

theorem Law.before_mean {α β : Type} [Fintype α] [Fintype β]
    (p : Law α) (k : α → β) {x : α} (h : 0 < (p.mean k).p x) :
    ∃ y, 0 < p.p y ∧ k y = k x := by
  apply p.preimage_pos
  rcases ((p.map k).nn (k x)).eq_or_lt with e|e
  · change 0 < (p.map k).p (k x) / degree k x at h
    simp [← e] at h
  exact e

variable [Fintype V]

theorem after_hub {a : E × E} (ij : i ≠ j) (h : ∀ a, 0 < p.p a → w a.1 i = w a.2 i)
    (ha : 0 < (p.mean (hubKey w j)).p a) : w a.1 i = w a.2 i := by
  obtain ⟨b,hb,e⟩ := p.before_mean _ ha
  have v : apart w j b.1 = apart w j a.1 := congrArg Prod.snd e
  have u : b.2 = a.2 := congrArg Prod.fst e
  rw [← (apart_iff _ _ _ _).mp v _ ij,← u,h b hb]

theorem refresh_close (hi : i.val = 0) (hj : j.val+1 = r)
    (g : ∀ a, 0 < p.p a → Compatible w a.1 a.2) (a : E × E)
    (ha : 0 < ((p.mean (hubKey w j)).mean (key w i)).p a) : closing w a = 1 := by
  obtain ⟨b,hb,h⟩ := (p.mean (hubKey w j)).before_mean _ ha
  obtain ⟨c,hc,e⟩ := p.before_mean _ hb
  have u : c.2 = b.2 := congrArg Prod.fst e
  have v := congrArg Prod.fst h
  change b.1 = a.1 at v
  have d : apart w i b.2 = apart w i a.2 := congrArg Prod.snd h
  have t : apart w j c.1 = apart w j b.1 := congrArg Prod.snd e
  rw [← u] at d
  rw [v] at t
  exact if_pos (reclose (a:=c) (b:=a) hi hj t d (g _ hc).rev)

theorem hub_gain [Nonempty E] (hw : Function.Injective w) (hp : UniformHub p)
    (h : ∀ a, 0 < p.p a → w a.1 j = w a.2 j) :
    p.H + (log (Fintype.card E) - (r-1:ℝ)*log (Fintype.card V)) ≤
      (p.mean (hubKey w j)).H := by
  have eq : (p.map (hubKey w j)).H = p.H := by
    apply p.H_map_injective
    intro a b ha hb e
    have d : a.2 = b.2 := congrArg Prod.fst e
    have v : apart w j a.1 = apart w j b.1 := congrArg Prod.snd e
    refine Prod.ext (hw ?_) d
    funext u
    by_cases t : u = j
    · rw [t,h a ha,h b hb,d]
    exact (apart_iff _ _ _ _).mp v _ t
  rw [Law.mean_H,eq]
  simp only [hub_degree]
  rw [hp (fun z => log (degree (apart w j) z))]
  apply add_le_add le_rfl
  have e := uniform_degree (apart w j)
  rwa [log_key_card j] at e

theorem current_gain [Nonempty E] (hw : Function.Injective w) (hp : UniformCurrent p)
    (h : ∀ a, 0 < p.p a → w a.1 i = w a.2 i) :
    p.H + (log (Fintype.card E) - (r-1:ℝ)*log (Fintype.card V)) ≤
      (p.mean (key w i)).H := by
  have eq : (p.map (key w i)).H = p.H := by
    apply p.H_map_injective
    intro a b ha hb e
    have d := congrArg Prod.fst e
    change a.1 = b.1 at d
    have v : apart w i a.2 = apart w i b.2 := congrArg Prod.snd e
    refine Prod.ext d (hw ?_)
    funext u
    by_cases t : u = i
    · rw [t,← h a ha,← h b hb,d]
    exact (apart_iff _ _ _ _).mp v _ t
  rw [Law.mean_H,eq]
  exact add_le_add le_rfl ((stable_relation w).base p hp i)

end FormalResearch.Discrete.Tight
