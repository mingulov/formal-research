import FormalResearch.Discrete.FanTollCount

/-!
# The exceptional heavy row cannot be deficient
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

theorem toll_erase (R : (Fin 2 → V) → Prop) (s : Law V) {x : V} (v : x ∈ H) (y : V) :
    tollSlice R s H y = tollSlice R s (H.erase x) y + s.p x*brushMark R x y := by
  rw [toll_slice,toll_slice,tollLive,tollLive,filter_erase]
  by_cases b : R (sides x y)
  · rw [brushMark,if_pos b,mul_one,sum_erase_add _ _ (mem_filter.mpr ⟨v,b⟩)]
  rw [brushMark,if_neg b,mul_zero,add_zero,erase_eq_of_notMem (by simp [b])]

theorem toll_no_heavy (p : 1/2 ≤ P) (m : P < tollMass s H)
    (e : q.av (brushCol R s) = P) (f : ∀ x ∈ H, brushRow R q x < u)
    (z : tollHigh R s q H P) (l : u ≤ 1/2) :
    ∀ x ∈ H, s.p x ≤ P := by
  intro x h
  by_contra! b
  let D := s.p x-(1-tollMass s H)
  have dp : 0 < D := by unfold D;linarith only [p,b,m]
  have g : q.av (brushCol R s) ≤ q.av (fun y => 1-tollMass s H +
      D*brushMark R x y + tollSlice R s (H.erase x) y) := by
    apply toll_supported
    intro y v
    have w := toll_erase R s h y
    by_cases a : R (sides x y)
    · rw [brushMark,if_pos a,mul_one] at w ⊢
      have j : P ≤ brushCol R s y := by
        apply le_trans b.le
        rw [← Law.mass_single]
        exact s.mass_le (fun i q => (show i=x from q).symm ▸ a)
      rw [z y v j,w]
      unfold D
      linarith
    have t := toll_base R s H y
    rw [w] at t
    rw [brushMark,if_neg a,mul_zero] at t ⊢
    linarith only [t]
  rw [e,Law.av_add,Law.av_add,Law.av_const,Law.av_scale] at g
  have i := game_slice_mean (B:=fun j => j ∈ H.erase x)
    (fun i j => (f i (mem_erase.mp j).2).le) s
  change q.av (tollSlice R s (H.erase x)) ≤ u*tollMass s (H.erase x) at i
  have r : tollMass s (H.erase x) + s.p x = tollMass s H := by
    rw [toll_mass,toll_mass,sum_erase_add _ _ h]
  have a := mul_lt_mul_of_pos_left (f x h) dp
  change D*q.av (brushMark R x) < D*u at a
  have k := mul_le_mul_of_nonneg_right l (by linarith only [p,m] : 0 ≤ 2*tollMass s H-1)
  unfold D at g a
  linarith only [g,i,a,k,p,congrArg (fun t => u*t) r]

theorem toll_massive (p : 1/2 ≤ P) (e : q.av (brushCol R s) = P)
    (f : ∀ x ∈ H, brushRow R q x < u) (z : tollHigh R s q H P) (l : u ≤ 1/2) :
    1 < H.card*u := by
  have m := toll_many (by linarith only [p]) (by linarith only [l]) e f z
  have v := toll_no_heavy p m e f z l
  have g := toll_supported (toll_price p m z v)
  rw [e,Law.av_add,Law.av_const,Law.av_scale] at g
  by_contra! w
  have t := mul_lt_mul_of_pos_left (toll_strict w f)
    (by linarith only [m,p] : 0 < P+tollMass s H-1)
  linarith only [t,g]

end FormalResearch.Discrete.Paths.Fan
