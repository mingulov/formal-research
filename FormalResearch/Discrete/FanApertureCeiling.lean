import FormalResearch.Discrete.FanApertureUniform

/-!
# All densities up to a ceiling: the exact two-width criterion
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

def apertureBand (A : Pattern 2 I E) (N : ℕ) (D C : ℝ) :=
  ∀ {P : ℝ}, 0 < P → P ≤ D → SpreadAt A N P C

theorem aperture_band_low (s : ClusterRows A U W J i j) (len : J.card = d)
    (hp : 0 < P) (l : P ≤ D) (kc : 1 ≤ K) (b : (W.card:ℝ)*n*D^U.card ≤ K) :
    SpreadAt A n P (exp (3+((d:ℝ)+1)*(9*K/D))) := by
  intro V _ size p R e
  have a : 1 ≤ U.card := card_pos.mpr ⟨_,(cluster_shared s).1⟩
  have z := hp.trans_le l
  have q := zero_lt_one.trans_le kc
  have g : (W.card:ℝ)*n*P^U.card ≤ K*P/D := by
    rw [le_div_iff₀ z]
    have t : P^U.card*D ≤ D^U.card*P := by
      rw [show P^U.card = P^(U.card-1)*P by rw [← pow_succ,Nat.sub_add_cancel a],
        show D^U.card = D^(U.card-1)*D by rw [← pow_succ,Nat.sub_add_cancel a]]
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le l (U.card-1))
        (mul_pos hp z).le]
    linarith only [mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (W.card:ℝ)*n),
      mul_le_mul_of_nonneg_right b hp.le]
  have nb : 1 ≤ W.card := a.trans s.size
  obtain ⟨v,_,u,w⟩ := aperture_column hp e size nb (le_refl 1) g
  rw [show 9*((1:ℕ):ℝ)*(K*P/D)/P = 9*K/D by push_cast; field_simp] at w
  simp only [Nat.cast_one,one_mul] at u
  refine spread_column s hp e (by positivity) (by positivity) u w ?_
  have t : (U.card:ℝ)+W.card+1 ≤ 3*W.card := by
    exact_mod_cast (show U.card+W.card+1 ≤ 3*W.card by have := s.size; omega)
  rw [len,← mul_div_assoc,mul_one]
  exact add_le_add_left ((div_le_iff₀ (by positivity : 0 < (W.card:ℝ))).mpr t) _

def apertureMargin (D : ℝ) := min D (min (1/2) (1-D))

theorem aperture_margin (n : 0 < D) (l : D < 1) :
    0 < apertureMargin D ∧ apertureMargin D ≤ D ∧ apertureMargin D ≤ 1/2 ∧
      D ≤ 1-apertureMargin D := by
  unfold apertureMargin
  have u := min_le_right D (min (1/2) (1-D))
  exact ⟨lt_min n (lt_min (by norm_num) (by linarith)),min_le_left _ _,
    u.trans (min_le_left _ _),by linarith only [u.trans (min_le_right _ _)]⟩

theorem aperture_band_upper (d : ℕ) (n : 0 < D) (l : D < 1) (q : 1/2 < Q) (kc : 1 ≤ K) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I) (N : ℕ), ClusterRows A U W J i j → J.card = d →
      (U.card:ℝ)*N*D^U.card ≤ K → (W.card:ℝ)*N*(min D Q)^U.card ≤ K →
        apertureBand A N D C := by
  obtain ⟨g,_,w,v⟩ := aperture_margin n l
  obtain ⟨B,t⟩ := aperture_window_sufficient d g q kc
  refine ⟨max B (exp (3+((d:ℝ)+1)*(9*K/(min D Q)))),?_⟩
  intro I E _ _ A U W J i j N s len x y P hp pl V _ size p R e
  rcases le_or_gt P Q with a|a
  · exact spread_enlarge (aperture_band_low s len hp (le_min pl a) kc y size p R e)
      (le_max_right _ _)
  have b : apertureWindow P Q U.card W.card N ≤ K := by
    rw [apertureWindow,apertureWidth,if_neg a.not_ge]
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le pl _) (by positivity)) x
  exact spread_enlarge (t _ _ _ _ _ _ _ _ s len (w.trans (q.trans a).le) (pl.trans v) b
    size p R e) (le_max_left _ _)

end FormalResearch.Discrete.Paths.Fan
