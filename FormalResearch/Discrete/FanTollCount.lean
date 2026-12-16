import FormalResearch.Discrete.FanTollHigh

/-!
# Exposing an expensive column by charging its deficient neighbors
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

def tollLive (R : (Fin 2 → V) → Prop) (H : Finset V) (y : V) :=
  H.filter fun x => R (sides x y)

def tollCount (R : (Fin 2 → V) → Prop) (H : Finset V) (y : V) : ℝ :=
  (tollLive R H y).card

theorem toll_mass (s : Law V) (H : Finset V) :
    tollMass s H = ∑ x ∈ H, s.p x := by
  simp [tollMass,Law.mass,Law.av,mul_ite,sum_ite_mem]

theorem toll_slice (R : (Fin 2 → V) → Prop) (s : Law V) (H : Finset V) (y : V) :
    tollSlice R s H y = ∑ x ∈ tollLive R H y, s.p x := by
  rw [← toll_mass]
  simp [tollSlice,gameSlice,tollMass,tollLive]

theorem toll_counts (R : (Fin 2 → V) → Prop) (q : Law V) (H : Finset V) :
    q.av (tollCount R H) = ∑ x ∈ H, brushRow R q x := by
  have e (y) : tollCount R H y = ∑ x ∈ H, brushMark R x y := by
    rw [tollCount,tollLive,natCast_card_filter]
    rfl
  simp only [Law.av,brushRow,e,mul_sum]
  exact sum_comm

theorem toll_strict (b : (H.card:ℝ)*u ≤ 1)
    (f : ∀ x ∈ H, brushRow R q x < u) : q.av (tollCount R H) < 1 := by
  rw [toll_counts]
  rcases H.eq_empty_or_nonempty with z|z
  · simp [z]
  exact lt_of_lt_of_le (sum_lt_sum_of_nonempty z f) (by simpa only [sum_const,nsmul_eq_mul] using b)

theorem toll_base (R : (Fin 2 → V) → Prop) (s : Law V) (H : Finset V) (y : V) :
    brushCol R s y ≤ 1-tollMass s H + tollSlice R s H y := by
  have n := (game_slice_bound R (fun x => x ∉ H) s y).2
  rw [mass_compl] at n
  rw [game_slice_split R (fun x => x ∈ H)]
  exact (add_comm _ _).le.trans (add_le_add_left n _)

theorem toll_price (p : 1/2 ≤ P) (m : P < tollMass s H)
    (z : tollHigh R s q H P) (l : ∀ x ∈ H, s.p x ≤ P)
    (y : V) (v : 0 < q.p y) :
    brushCol R s y ≤ 1-tollMass s H + (P+tollMass s H-1)*tollCount R H y := by
  rcases lt_trichotomy (tollLive R H y).card 1 with a|a|a
  · have i := card_eq_zero.mp (show (tollLive R H y).card=0 by omega)
    have f := toll_base R s H y
    rw [toll_slice,i,sum_empty] at f
    rw [tollCount,i,card_empty,Nat.cast_zero,mul_zero]
    exact f
  · rw [tollCount,a,Nat.cast_one,mul_one]
    rcases le_or_gt (brushCol R s y) P with f|f
    · linarith only [f]
    obtain ⟨x,b⟩ := card_eq_one.mp a
    have d : x ∈ H := (mem_filter.mp
      (show x ∈ tollLive R H y by rw [b];exact mem_singleton_self _)).1
    rw [z y v f.le,toll_slice,b,sum_singleton]
    linarith only [l x d]
  have w : brushCol R s y ≤ tollMass s H := by
    rcases le_or_gt (brushCol R s y) P with f|f
    · exact f.trans m.le
    rw [z y v f.le]
    exact (game_slice_bound _ _ _ _).2
  have j : 2 ≤ tollCount R H y := by
    unfold tollCount
    exact_mod_cast (show 2 ≤ (tollLive R H y).card by omega)
  linarith only [w,p,mul_le_mul_of_nonneg_left j
    (by linarith only [m,p] : 0 ≤ P+tollMass s H-1)]

end FormalResearch.Discrete.Paths.Fan
