import FormalResearch.Discrete.FanHolder

/-!
# Resampling a set of independent letters

Averaging over a set of coordinates is the same as averaging
successively in each of them, including for nonuniform alphabets.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


def refresh (a : Law V) (T : Finset I) (f : (I → V) → ℝ) (x : I → V) :=
  (iid I a).av (fun y => f (splice T x y))

theorem refresh_nn (a : Law V) (T : Finset I) {f : (I → V) → ℝ}
    (h : ∀ x, 0 ≤ f x) (x : I → V) : 0 ≤ refresh a T f x :=
  av_nn _ (fun _ => h _)

theorem refresh_average (a : Law V) (T : Finset I) (f : (I → V) → ℝ) :
    (iid I a).av (refresh a T f) = (iid I a).av f := by
  let q := iid I a
  have g : (q.independent q).av (fun z => f (splice T z.1 z.2)) =
      (q.independent q).av (fun z => f z.1) := by
    unfold Law.av
    conv_rhs => rw [← Equiv.sum_comp (swap T)]
    apply sum_congr rfl
    rintro ⟨x,y⟩ _
    simp only [Law.independent,swap,Equiv.coe_fn_mk,q,iid,swap_weight]
  rw [Law.independent_av,Law.independent_av] at g
  simp only [Law.av_const] at g
  exact g

theorem refresh_empty (a : Law V) (f : (I → V) → ℝ) (x : I → V) :
    refresh a ∅ f x = f x := by
  have e (y : I → V) : splice ∅ x y = x := by ext; simp [splice]
  simp only [refresh,e,Law.av_const]

theorem refresh_insert (a : Law V) {j : I} {T : Finset I} (hj : j ∉ T)
    (f : (I → V) → ℝ) (x : I → V) :
    refresh a (insert j T) f x = refresh a {j} (refresh a T f) x := by
  let h (z : I → V) := f (splice (insert j T) x z)
  have e (y z : I → V) :
      splice (insert j T) x (splice T y z) = splice T (splice {j} x y) z := by
    ext i
    by_cases v : i = j
    · simp [splice,v,hj]
    by_cases w : i ∈ T <;> simp [splice,v,w]
  change (iid I a).av h = _
  rw [← refresh_average a T h]
  apply Law.av_congr
  intro y _
  apply Law.av_congr
  intro z _
  exact congrArg f (e y z)

theorem refresh_on (a : Law V) {U : Finset I} {f : (I → V) → ℝ} (see : Sees U f)
    (x : I → V) : refresh a U f x = (iid I a).av f := by
  apply Law.av_congr
  intro y _
  exact see _ _ (by intro i h; simp [splice,h])

theorem omit_refresh (a : Law V) (T : Finset I) {f : (I → V) → ℝ} {U : Finset I}
    {j : I} (see : Sees (U.erase j) f) (x y : I → V) :
    refresh a T f (splice {j} x y) = refresh a T f x := by
  apply Law.av_congr
  intro z _
  apply see
  intro k hk
  by_cases v : k ∈ T <;> simp [splice,v,(mem_erase.mp hk).1]

end FormalResearch.Discrete.Paths.Fan
