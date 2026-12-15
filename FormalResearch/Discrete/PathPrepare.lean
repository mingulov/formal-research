import FormalResearch.Discrete.PathPattern

/-!
# Link sampling and the expected extension costs

One law on all earlier coordinates controls every earlier marginal
and every last-part extension cost simultaneously. For an active
last-part variable, test the anchor and precisely its earlier shadow.
For an isolated variable the test is unnecessary and the cost is zero.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {r : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def Controls (p : Fin r → Law V) (t : Law (Assignment r I V)) (w : Assignment r I ℕ)
    (d : ℝ) :=
  ∀ (S : Scope r I) (f : Assignment r I V → ℝ), Local S f → t.Supports f →
    Budget (prior p) t f (-((price w S : ℝ)*log d))

structure Sampler (A : Pattern r I E) (p : Fin r → Law V) (R : (Fin r → V) → Prop)
    (t : Law (Assignment r I V)) : Prop where
  good : ∀ x, 0 < t.p x → fits A R x
  control : Controls p t (paths A) (density p R)

structure Prepared (A : Pattern (r+1) I E) (p : Fin (r+1) → Law V)
    (R : (Fin (r+1) → V) → Prop) (t : Law (Assignment r I V)) : Prop where
  control : Controls (earlier p) t (paths (earlier A)) (density p R)
  pos : ∀ y, 0 < t.p y → ∀ v, 0 < allowed (accepts A R v) (p 0) y
  pay : ∀ v, t.av (fun y => -log (allowed (accepts A R v) (p 0) y)) ≤
    -((charge A (paths (earlier A)) v : ℝ)*log (density p R))

variable {A : Pattern (r+1) I E} {R : (Fin (r+1) → V) → Prop}
    {p : Fin (r+1) → Law V}

omit [DecidableEq I] in
theorem test_local (v : I) (z : V) :
    Local (neighbors A v)
      (fun y => extensionTest (accepts A R v) (p 0) (z,y)) := by
  intro x y he
  simp only [extensionTest,allowed,accepts_local A R v x y he]

theorem prepare (hd : 0 < density p R)
    (ih : ∀ z, 0 < density (earlier p) (link R z) →
      ∃ t, Sampler (earlier A) (earlier p) (link R z) t) :
    ∃ t, Prepared A p R t := by
  let q (z : V) := density (earlier p) (link R z)
  have nn (z : V) : 0 ≤ q z := Law.mass_nonneg _ _
  have norm : density p R = (p 0).av q := density_link p R
  have pos : 0 < (p 0).av q := norm ▸ hd
  let a := tilt (p 0) q nn
  have active (z : V) (hz : 0 < a.p z) : 0 < (p 0).p z ∧ 0 < q z := (tilt_pos pos z).mp hz
  have ex (z : V) : ∃ t, 0 < a.p z → Sampler (earlier A) (earlier p) (link R z) t := by
    by_cases hz : 0 < a.p z
    · obtain ⟨t,ht⟩ := ih z (active z hz).2
      exact ⟨t,fun _ => ht⟩
    exact ⟨prior (earlier p),fun h => (hz h).elim⟩
  choose k hk using ex
  let t := draw a k
  have good (x : V × Assignment r I V) (hx : 0 < t.p x) (v : I) :
      accepts A R v x.2 x.1 := by
    obtain ⟨hz,hy⟩ := draw_pos.mp hx
    exact fun e _ => (hk x.1 hz).good _ hy e
  have ext (x : V × Assignment r I V) (hx : 0 < t.p x) (v : I) :
      0 < allowed (accepts A R v) (p 0) x.2 :=
    allowed_pos (active _ (draw_pos.mp hx).1).1 (good x hx v)
  refine ⟨t.map Prod.snd,?_,?_,?_⟩
  · intro S f dep supp
    rw [norm]
    refine anchor_earlier pos (prior (earlier p)) (Nat.cast_nonneg _) f ?_
    intro z hz
    refine (hk z hz).control S f dep ⟨supp.1,?_⟩
    intro y hy
    exact supp.2 y (t.map_pos Prod.snd (z,y) (draw_pos.mpr ⟨hz,hy⟩))
  · intro y hy v
    obtain ⟨x,hx,rfl⟩ := t.preimage_pos Prod.snd y hy
    exact ext x hx v
  intro v
  by_cases hv : ∃ e, A 0 e = v
  · let w := charge A (paths (earlier A)) v
    have low : 1 ≤ w := by simp [w,charge,hv]
    have cmp : price (paths (earlier A)) (neighbors A v) ≤ w := by simp [w,charge,hv]
    apply extension_budget (prior (earlier p)) (fun x hx => good x hx v)
    rw [norm]
    refine anchor_joint pos _ (w := (w:ℝ)) (by exact_mod_cast low)
      _ (extension_nn _ _) ?_
    intro z hz
    let f (y : Assignment r I V) := extensionTest (accepts A R v) (p 0) (z,y)
    have supp : (k z).Supports f := by
      refine ⟨fun _ => extension_nn _ _ _,?_⟩
      intro y hy
      have h : 0 < t.p (z,y) := draw_pos.mpr ⟨hz,hy⟩
      unfold f extensionTest
      rw [if_pos (good (z,y) h v)]
      exact inv_pos.mpr (ext (z,y) h v)
    obtain ⟨a₀,b₀⟩ := (hk z hz).control (neighbors A v) f (test_local v z) supp
    refine ⟨a₀,b₀.trans (add_le_add_right (neg_le_neg ?_) _)⟩
    exact mul_le_mul_of_nonpos_right (Nat.cast_le.mpr cmp)
      (log_nonpos (active z hz).2.le (Law.mass_one _ _))
  have one (y) : allowed (accepts A R v) (p 0) y = 1 := by
    have all (z) : accepts A R v y z := fun e he => (hv ⟨e,he⟩).elim
    simp [allowed,Law.mass,all,Law.av_const]
  simp [one,Law.av_const,charge,hv]

end FormalResearch.Discrete.Paths
