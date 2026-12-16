import FormalResearch.Discrete.FanApertureLow

/-!
# Above one half a separate hub choice removes the long width
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

def apertureHighPrice (P K : ℝ) (d k : ℕ) :=
  exp (2+1/(P-1/2)+((d:ℝ)*(9*k*K/P)+9*k*(K/(1-P))/P))

theorem aperture_high (s : ClusterRows A U W J i j) (len : J.card = d)
    (hp : 1/2 < P) (pl : P < 1) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ n) (kc : 1 ≤ K) (nk : 1 ≤ k)
    (q : 2/(k:ℝ) ≤ P-1/2) (u : (U.card:ℝ)*n*P^U.card ≤ K) :
    Spread A p R (apertureHighPrice P K d k) := by
  have na : 1 ≤ U.card := card_pos.mpr ⟨_,(cluster_shared s).1⟩
  have nb := na.trans s.size
  have p' : 0 < P := by linarith
  have l := sub_pos.mpr pl
  have delta := sub_pos.mpr hp
  have nk' := zero_le_one.trans kc
  obtain ⟨x,u₁,u₂,u₃⟩ := aperture_column p' e size na nk u
  obtain ⟨z,v₁,v₂,v₃⟩ := aperture_column p' e size nb nk (aperture_long p' pl na s.size u)
  let X := fun a => R (sides a x)
  let Z := fun a => R (sides a z)
  let F := fun a => X a ∧ Z a
  obtain ⟨a₁,a₂⟩ := aperture_slack na nk
  obtain ⟨b₁,b₂⟩ := aperture_slack nb nk
  have w : P-1/2 ≤ (p 1).mass F := by
    change _ ≤ (p 1).mass X at u₁
    change _ ≤ (p 1).mass Z at v₁
    have q' : 1/(k:ℝ)+1/k ≤ P-1/2 := by rw [← add_div,one_add_one_eq_two]; exact q
    exact le_trans (by linarith only [q',a₁,b₁,u₁,v₁]) (spread_overlap _ X Z)
  have cost : P ≤ (1+1/(P-1/2))*(p 1).mass F := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact pl.le.trans ((one_le_div delta).mpr w |>.trans
      (le_add_of_nonneg_left (Law.mass_nonneg _ _)))
  unfold apertureHighPrice
  refine spread_box s p' e (y:=9*k*K/P) (t:=9*k*(K/(1-P))/P) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (X:=X) (Z:=Z) (Y:=fun v => v=x) (H:=fun v => v=z)
    u₂ v₂ cost (by rw [Law.mass_single]; exact u₃)
    (by rw [Law.mass_single]; exact v₃) (fun _ h => h)
    (fun _ _ _ _ h g => g.symm ▸ h) (fun _ _ _ _ h g => g.symm ▸ h) ?_
  rw [len]
  linarith only [a₂,b₂]

theorem aperture_sufficient (d : ℕ) (hp : 0 < P) (pl : P < 1) (kc : 1 ≤ K) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I) (N : ℕ),
      ClusterRows A U W J i j → J.card = d → apertureScore P U.card W.card N ≤ K →
        SpreadAt A N P C := by
  rcases le_or_gt P (1/2) with l|l
  · refine ⟨exp (3+((d:ℝ)+1)*(9*K/P)),?_⟩
    intro I E _ _ A U W J i j N s len u V _ size p R e
    exact aperture_low s len hp e size kc (by simpa only [apertureScore,apertureWidth,if_pos l] using u)
  obtain ⟨k,b⟩ := exists_nat_gt (2/(P-1/2))
  have g : (0:ℝ) < k := (div_pos (by norm_num) (sub_pos.mpr l)).trans b
  have n : 1 ≤ k := Nat.cast_pos.mp g
  have q : 2/(k:ℝ) ≤ P-1/2 := by
    rw [div_le_iff₀ g]
    linarith only [(div_lt_iff₀ (sub_pos.mpr l)).mp b]
  refine ⟨apertureHighPrice P K d k,?_⟩
  intro I E _ _ A U W J i j N s len u V _ size p R e
  exact aperture_high s len l pl e size kc n q
    (by simpa only [apertureScore,apertureWidth,if_neg l.not_ge] using u)

end FormalResearch.Discrete.Paths.Fan
