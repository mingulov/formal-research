import FormalResearch.Discrete.PackedPlaneRank

/-!
# Finite differences and algebraic degree over additive groups
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {V W R : Type} [AddCommGroup V] [AddCommGroup W]
  {m n : ℕ}

def slide (u : V) (f : V → W) (x : V) := f (x + u) - f x

/-- Degree at most d: all (d+1)-fold additive differences vanish. -/
def Grade : ℕ → (V → W) → Prop
  | 0, f => ∀ x y, f x = f y
  | d+1, f => ∀ u, Grade d (slide u f)

theorem grade_const (a : W) (d : ℕ) : Grade d (fun _ : V => a) := by
  induction d generalizing a with
  | zero => exact fun _ _ => rfl
  | succ d ih => exact fun _ => ih (a-a)

theorem grade_mono {f : V → W} (p : Grade m f) (e : m ≤ n) : Grade n f := by
  induction n generalizing m f with
  | zero => simpa [show m=0 by omega] using p
  | succ n ih =>
    intro u
    cases m with
    | zero =>
      have z : slide u f = fun _ => 0 := funext fun x => sub_eq_zero.mpr (p _ x)
      rw [z]
      exact grade_const _ _
    | succ m => exact ih (p u) (by omega)

theorem grade_add {f g : V → W} (p : Grade m f) (q : Grade m g) :
    Grade m (fun x => f x + g x) := by
  induction m generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (p x y) (q x y)
  | succ m ih =>
    intro u
    rw [show slide u (fun x => f x + g x) = fun x => slide u f x + slide u g x by
      funext x; simp only [slide,sub_eq_add_neg,neg_add]; exact add_add_add_comm _ _ _ _]
    exact ih (p u) (q u)

theorem grade_pull {f : V → W} (p : Grade m f) {U : Type} [AddCommGroup U]
    (g : U → V) (h : ∀ x u, g (x+u) = g x + g u) :
    Grade m (fun x => f (g x)) := by
  induction m generalizing f with
  | zero => exact fun _ _ => p _ _
  | succ m ih =>
    intro u
    rw [show slide u (fun x => f (g x)) = fun x => slide (g u) f (g x) by
      funext x; simp only [slide,h]]
    exact ih (p _)

theorem grade_push {f : V → W} (p : Grade m f) {U : Type} [AddCommGroup U]
    (g : W → U) (h : ∀ x u, g (x-u) = g x - g u) :
    Grade m (fun x => g (f x)) := by
  induction m generalizing f with
  | zero => exact fun _ _ => congrArg g (p _ _)
  | succ m ih =>
    intro u
    rw [show slide u (fun x => g (f x)) = fun x => g (slide u f x) by
      funext x; simp only [slide,h]]
    exact ih (p _)

theorem grade_shift {f : V → W} (p : Grade m f) (a : V) :
    Grade m (fun x => f (x+a)) := by
  induction m generalizing f with
  | zero => exact fun _ _ => p _ _
  | succ m ih =>
    intro u
    rw [show slide u (fun x => f (x+a)) = fun x => slide u f (x+a) by
      funext x; simp only [slide,add_right_comm x u a]]
    exact ih (p _)

theorem grade_linear {f : V → W} (h : ∀ x u, f (x+u) = f x + f u) :
    Grade 1 f := by
  intro u
  rw [show slide u f = fun _ => f u by funext x; simp only [slide,h,add_sub_cancel_left]]
  exact grade_const _ _

theorem grade_mul [CommRing R] {f g : V → R} (p : Grade m f) (q : Grade n g) :
    Grade (m+n) (fun x => f x * g x) := by
  induction m generalizing n f g with
  | zero =>
    rw [zero_add,show (fun x => f x * g x) = fun x => f 0 * g x from
      funext fun x => congrArg (· * g x) (p x 0)]
    exact grade_push q (f 0 * ·) (fun _ _ => mul_sub _ _ _)
  | succ m ih =>
    induction n generalizing f g with
    | zero =>
      rw [add_zero,show (fun x => f x * g x) = fun x => f x * g 0 from
        funext fun x => congrArg (f x * ·) (q x 0)]
      exact grade_push p (· * g 0) (fun _ _ => sub_mul _ _ _)
    | succ n ih' =>
      rw [Nat.add_succ]
      intro u
      rw [show slide u (fun x => f x * g x) =
          fun x => slide u f x * g (x+u) + f x * slide u g x by
        funext x; unfold slide; ring]
      apply grade_add
      · rw [show m+1+n = m+(n+1) by omega]
        exact ih (p u) (grade_shift q u)
      exact ih' p (q u)

end FormalResearch.Discrete.Tight.Packed
