import FormalResearch.Discrete.FanSpreadLabels

/-!
# The nested binary branch has constant cost at any multiplicity
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {x y : V}

theorem spread_common (r : ClusterRows A U W J i j)
    (hp : 0 < P) (pl : P < 1) (e : Paths.density p R = P)
    (pair : ∀ v, v = x ∨ v = y) (g : P ≤ brushCol R (p 1) y)
    (m : (1-(p 0).p y)*brushCol R (p 1) x+(p 0).p y*brushCol R (p 1) y = P)
    (t : (p 0).p y ≤ P^U.card) (l : P/2 ≤ brushCol R (p 1) x)
    (h : ∀ s, R (sides s x) → R (sides s y)) :
    Spread A p R (exp 5) := by
  have a : 1 ≤ U.card := card_pos.mpr ⟨i,(cluster_shared r).1⟩
  have b := a.trans r.size
  let X := fun s => R (sides s x)
  let Z := fun s => R (sides s y)
  let T := fun _ : V => True
  have k := (brush_col (R:=R) (p 1) y).2
  have f : P ≤ (1+2/U.card)*(p 1).mass X :=
    spread_low_fee a (spread_low hp pl a ((p 0).nn y) t m k) l
  have z : P ≤ (1+1)*(p 1).mass X := by
    change P ≤ (1+1)*brushCol R (p 1) x
    linarith only [l]
  have free (d : ℕ) : P^d ≤ (1+0)*(p 0).mass T := by
    simpa [T,Law.mass,Law.av_const] using (pow_le_one₀ (n:=d) hp.le pl.le)
  have valid : ∀ s v, 0 < (p 1).p s → 0 < (p 0).p v → X s → T v → R (sides s v) := by
    intro s v _ _ u _
    rcases pair v with rfl|rfl
    · exact u
    exact h s u
  rcases le_total (P^W.card) ((p 0).p y) with j'|j'
  · have u : P ≤ (1+0)*(p 1).mass Z := by rw [add_zero,one_mul]; exact g
    have v : P^W.card ≤ (1+0)*(p 0).mass (fun s => s=y) := by
      rw [add_zero,one_mul,Law.mass_single]; exact j'
    refine spread_box r hp e (by positivity) le_rfl zero_le_one le_rfl le_rfl
      f u z (free _) v (fun s l => ⟨l,h s l⟩) valid
      (fun _ t _ _ w y' => by change t=y at y'; exact y'.symm ▸ w) ?_
    rw [mul_div_cancel₀ _ (by positivity : (U.card:ℝ) ≠ 0)]
    norm_num
  have w : P ≤ (1+2/W.card)*(p 1).mass X :=
    spread_low_fee b (spread_low hp pl b ((p 0).nn y) j' m k) l
  refine spread_box r hp e (by positivity) (by positivity) zero_le_one le_rfl le_rfl
    f w z (free _) (free _) (fun _ s => ⟨s,s⟩) valid valid ?_
  rw [mul_div_cancel₀ _ (by positivity : (U.card:ℝ) ≠ 0),
    mul_div_cancel₀ _ (by positivity : (W.card:ℝ) ≠ 0)]
  norm_num

end FormalResearch.Discrete.Paths.Fan
