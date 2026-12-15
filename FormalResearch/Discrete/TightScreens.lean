import FormalResearch.Discrete.TightBound

/-!
# Two coordinates that the closing constraint cannot see

For a link from current to hub, nontrivial cuts use neither the
first current coordinate i nor the last hub coordinate j. The
endpoint cuts are tautological. In addition every transfer keeps
the hub fixed, and a transfer starting at i forgets current i.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

variable {E V : Type} [Fintype E] {r : ℕ} {w : E → Fin r → V}
variable {s : Finset (Fin r)} {i j : Fin r} {p : Law (E × E)}

def hubKey (w : E → Fin r → V) (j : Fin r) (a : E × E) := (a.2,apart w j a.1)

omit [Fintype E] in
theorem reclose {a b : E × E} (hi : i.val = 0) (hj : j.val+1 = r)
    (e : apart w j a.1 = apart w j b.1) (d : apart w i a.2 = apart w i b.2)
    (h : Link w a.2 a.1) : Link w b.2 b.1 := by
  intro k hk
  by_cases z : k = 0
  · exact ⟨b.2,funext fun u => by simp [mixedWord,z]⟩
  by_cases f : k = r
  · exact ⟨b.1,funext fun u => by simp [mixedWord,f,u.isLt]⟩
  obtain ⟨x,hx⟩ := h k hk
  refine ⟨x,?_⟩
  rw [hx]
  funext u
  unfold mixedWord
  split
  · exact (apart_iff _ _ _ _).mp e _ (by intro h; subst u; omega)
  · exact (apart_iff _ _ _ _).mp d _ (by intro h; subst u; omega)

omit [Fintype E] in
theorem closing_fixed {a b : E × E} (hi : i.val = 0) (hj : j.val+1 = r)
    (e : apart w j a.1 = apart w j b.1) (d : apart w i a.2 = apart w i b.2) :
    closing w a = closing w b := by
  have t : Link w a.2 a.1 ↔ Link w b.2 b.1 :=
    ⟨reclose (a:=a) (b:=b) hi hj e d,reclose (a:=b) (b:=a) hi hj e.symm d.symm⟩
  simp only [closing,t]

theorem transfer_hub (hi : i.val = 0) (hj : j.val+1 = r) (L : List (Fin r))
    (a b : E × E) (e : hubKey w j a = hubKey w j b) :
    transfer (key w) L (closing w) a = transfer (key w) L (closing w) b := by
  obtain ⟨z,x⟩ := a
  obtain ⟨y,t⟩ := b
  have e1 : x = t := congrArg Prod.fst e
  have e2 : apart w j z = apart w j y := congrArg Prod.snd e
  have h : (fun u => closing w (z,u)) = (fun u => closing w (y,u)) := by
    funext u
    exact closing_fixed hi hj e2 rfl
  rw [transfer_tied,transfer_tied,e1,h]

variable [Fintype V]

theorem duplicate_right {f : E × E → ℝ} (g : ∀ a, 0 < p.p a → Synced w s a)
    (h : ∀ a b, key w i a = key w i b → f a = f b) :
    (duplicate w s i p).av f = p.av f := by
  rw [duplicate,Law.av_map,← p.clone_first (commonKey w s i) f]
  apply Law.av_congr
  rintro ⟨a,b⟩ ha
  obtain ⟨e,ua,ub⟩ := p.clone_support _ a b ha
  have t : apart w i b.2 = apart w i a.2 :=
    (apart_iff _ _ _ _).mpr fun u hu => (aligned (g _ ua) (g _ ub) e u hu).2.symm
  exact h _ _ (Prod.ext rfl t)

theorem duplicate_left {f : E × E → ℝ} (g : ∀ a, 0 < p.p a → Synced w s a)
    (h : ∀ a b, hubKey w j a = hubKey w j b → f a = f b) :
    (duplicate w s j p).av f = p.av f := by
  rw [duplicate,Law.av_map,← p.clone_second (commonKey w s j) f]
  apply Law.av_congr
  rintro ⟨a,b⟩ ha
  obtain ⟨e,ua,ub⟩ := p.clone_support _ a b ha
  have t : apart w j a.1 = apart w j b.1 :=
    (apart_iff _ _ _ _).mpr fun u hu => (aligned (g _ ua) (g _ ub) e u hu).1
  exact h _ _ (Prod.ext rfl t)

end FormalResearch.Discrete.Tight
