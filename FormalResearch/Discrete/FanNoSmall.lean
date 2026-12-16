import FormalResearch.Discrete.FanResponseCost

/-!
# An optimizer above the half-mean threshold skips all small jumps

Optimize on the input support augmented by zero. A low atom
could be moved to a mixture of a more efficient high one and zero.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem skips_low (n : ∀ i, 0 ≤ f i) (h : 0 < L)
    (e : s*w.av f = L) {o : V} (z : f o = 0)
    (b : BestOn w f (reliefAt (I:=Fin s) L f))
    (large : L < 2*(iid (Fin s) w).av (reliefAt L f)) :
    ∀ i, 0 < w.p i → 0 < f i → L < f i := by
  intro i live a
  by_contra! low
  let G := reliefAt (I:=Fin s) L f
  let T := coordinateResponse w G
  let v := iid (Fin s) w
  let U := v.av (usedAt L f)
  have cut (j : V) (r : f j ≤ L) : L*(T j-T o) ≤ (s:ℝ)*U*f j :=
    low_expect n h z r s w
  have every (j : V) : L*(T j-T o) ≤ (s:ℝ)*U*f j := by
    rcases le_total (f j) L with g|g
    · exact cut j g
    have r : f i*(T j-T o) ≤ f j*(T i-T o) := atom_order b z live a (low.trans g)
    apply le_of_mul_le_mul_left _ a
    linarith only [mul_le_mul_of_nonneg_left r h.le,
      mul_le_mul_of_nonneg_left (cut i low) (n j)]
  have g := w.av_le every
  rw [Law.av_scale,Law.av_sub,Law.av_const,Law.av_scale,
    mul_right_comm (s:ℝ),e,mul_comm L,mul_comm L U] at g
  have k := le_of_mul_le_mul_right g h
  have d : 2*v.av G - L + U ≤ w.av T - T o := deletion_expect n h.le e z
  change L < 2*v.av G at large
  linarith only [large,d,k]

theorem sorted_trial (n : ∀ i, 0 ≤ f i) (h : 0 < L)
    (e : s*w.av f = L) (large : L < 2*(1-trialValue s L w f)) :
    ∃ (Y : Type) (_ : Fintype Y) (v : Law Y) (g : Y → ℝ),
      (∀ i, 0 ≤ g i) ∧ s*v.av g = L ∧ trialValue s L v g ≤ trialValue s L w f ∧
      ∀ i, 0 < v.p i → 0 < g i → L < g i := by
  let g (i : Option V) := i.elim 0 f
  let a := w.map some
  let G := reliefAt (I:=Fin s) L g
  have z : g none = 0 := rfl
  have p (i : Option V) : 0 ≤ g i := by
    cases i with
    | none => exact le_rfl
    | some i => exact n _
  have t : a.av g = w.av f := by rw [show a = w.map some from rfl,Law.av_map]; rfl
  have v : (iid (Fin s) a).av G = 1-trialValue s L w f := by
    have m := block_map (fun _ : Fin s => w) (fun _ => some)
    unfold a iid
    rw [m,Law.av_map]
    change (iid (Fin s) w).av (fun x => 1-payoff L (∑ i, f (x i))) = _
    rw [Law.av_sub,Law.av_const]
    rfl
  obtain ⟨q,y,b,c⟩ := finite_best a g G
  have m : s*q.av g = L := by rwa [y,t]
  have u : (iid (Fin s) q).av G = 1-trialValue s L q g := by
    unfold G reliefAt relief
    rw [Law.av_sub,Law.av_const]
    rfl
  rw [v] at c
  refine ⟨Option V,_,q,g,p,m,?_,skips_low p h m z b ?_⟩
  · linarith only [u,c]
  · change L < 2*(iid (Fin s) q).av G
    linarith only [large,c]

end FormalResearch.Discrete.Paths.Fan
