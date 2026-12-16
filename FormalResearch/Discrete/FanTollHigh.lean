import FormalResearch.Discrete.FanCutoffSpectrum

/-!
# Any obstruction has excess mass on deficient rows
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

def tollSet (R : (Fin 2 → V) → Prop) (q : Law V) (u : ℝ) :=
  univ.filter fun x => brushRow R q x < u

def tollMass (s : Law V) (H : Finset V) := s.mass (fun x => x ∈ H)
def tollSlice (R : (Fin 2 → V) → Prop) (s : Law V) (H : Finset V) :=
  gameSlice R (fun x => x ∈ H) s

def tollHigh (R : (Fin 2 → V) → Prop) (s q : Law V) (H : Finset V) (P : ℝ) :=
  ∀ y, 0 < q.p y → P ≤ brushCol R s y → brushCol R s y = tollSlice R s H y

theorem toll_high (h : ¬ gameFree p R P a) :
    tollHigh R (p 1) (p 0) (tollSet R (p 0) (P^a)) P := by
  intro y v l
  apply Law.av_congr
  intro x w
  by_cases u : R (sides x y)
  · have z : x ∈ tollSet R (p 0) (P^a) :=
      mem_filter.mpr ⟨mem_univ _,lt_of_not_ge fun f => h ⟨x,y,u,w,v,f,l⟩⟩
    simp [brushMark,u,z]
  simp [brushMark,u]

theorem toll_supported {f g : V → ℝ} (v : ∀ y, 0 < q.p y → f y ≤ g y) :
    q.av f ≤ q.av g := by
  refine sum_le_sum ?_
  intro y _
  rcases (q.nn y).eq_or_lt with t|t
  · rw [← t,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (v y t) t.le

theorem toll_maximum {f : V → ℝ} (q : Law V) (e : q.av f = P)
    (v : ∀ y, 0 < q.p y → f y ≤ P) : ∀ y, 0 < q.p y → f y = P := by
  have d (y) (_ : y ∈ (univ : Finset V)) : q.p y*f y ≤ q.p y*P := by
    rcases (q.nn y).eq_or_lt with t|t
    · rw [← t,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (v y t) t.le
  have b : (∑ y, q.p y*f y) = ∑ y, q.p y*P := e.trans (q.av_const _).symm
  intro y p
  exact mul_left_cancel₀ p.ne' ((sum_eq_sum_iff_of_le d).mp b y (mem_univ _))

theorem toll_many (hp : 0 < P) (u1 : u < 1) (e : q.av (brushCol R s) = P)
    (f : ∀ x ∈ H, brushRow R q x < u) (z : tollHigh R s q H P) :
    P < tollMass s H := by
  by_contra! h
  have v : ∀ y, 0 < q.p y → brushCol R s y ≤ P := by
    intro y b
    rcases le_or_gt (brushCol R s y) P with j|j
    · exact j
    rw [z y b j.le]
    exact (game_slice_bound _ _ _ _).2.trans h
  have i : q.av (brushCol R s) = q.av (tollSlice R s H) :=
    q.av_congr fun y b => z y b (toll_maximum q e v y b).ge
  have w := game_slice_mean (B:=fun x => x ∈ H) (fun x h => (f x h).le) s
  change q.av (tollSlice R s H) ≤ u*tollMass s H at w
  have n : 0 ≤ tollMass s H := Law.mass_nonneg _ _
  rcases n.eq_or_lt with b|b
  · rw [← b,mul_zero] at w
    linarith only [w,e,i,hp]
  linarith only [w,e,i,h,mul_lt_mul_of_pos_right u1 b]

theorem toll_proper (q : Law V) (e : s.av (brushRow R q) = P) (l : u ≤ P) :
    (tollSet R q u).card < Fintype.card V := by
  let _ : Nonempty V := ⟨s.exists_pos.choose⟩
  obtain ⟨x,w⟩ := game_max s e
  rw [← card_univ]
  exact card_lt_card ⟨subset_univ _,fun z =>
    (l.trans w).not_gt (mem_filter.mp (z (mem_univ x))).2⟩

end FormalResearch.Discrete.Paths.Fan
