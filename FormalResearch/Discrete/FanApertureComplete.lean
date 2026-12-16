import FormalResearch.Discrete.FanApertureTail

/-!
# All the way to full density, bounded caps become necessary
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} {m n N : ι → ℕ}

theorem aperture_tail_required (q : 1/2 < Q) (l : Q < 1) (C : ℝ) :
    ∃ M : ℕ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I) (N : ℕ), ClusterRows A U W J i j →
        apertureTail A N Q C → N ≤ M := by
  obtain ⟨k,h⟩ := exists_nat_gt (max (2*C) 0)
  have c : 2*C < k := (le_max_left _ _).trans_lt h
  have z : (0:ℝ) < k := (le_max_right _ _).trans_lt h
  let _ : NeZero k := ⟨(Nat.cast_pos.mp z).ne'⟩
  obtain ⟨K,_,u⟩ := aperture_necessary (by linarith : 0 < Q) l (le_max_left 1 C)
  refine ⟨max 3 (max (2^k) ⌈2*K⌉₊),?_⟩
  intro I E _ _ A U W J i j N s v
  rcases le_total N 3 with y|y
  · exact y.trans (le_max_left _ _)
  have a : 1 ≤ U.card := card_pos.mpr ⟨i,(cluster_shared s).1⟩
  obtain ⟨P,lo,hi,e⟩ := permit_half_root a
  have hp : 0 < P := by linarith
  have pl : P ≤ 1 := hi.trans (sub_le_self _ (by positivity))
  refine le_trans ?_ (le_max_right _ _)
  rcases le_total Q P with b|b
  · refine le_trans ?_ (le_max_left _ _)
    by_contra! t
    let r := coin P hp.le pl
    obtain ⟨g,w⟩ := s.nonempty
    have f : Fintype.card (Fin k → Bool) ≤ N := by simpa [Fintype.card_fun] using t.le
    exact c.not_ge (permit_bit_paid (cluster_repeats s g w) hp (q:=r) e
      (v b f (permitCube k r) permitBit (permit_bit_density k r)))
  have g := u _ _ _ _ _ _ N s y
    (fun size p R d => spread_enlarge (v le_rfl size p R d) (le_max_right _ _))
  rw [apertureScore,apertureWidth,if_neg q.not_ge] at g
  have w : 1/2 ≤ Q^U.card := e.ge.trans (pow_le_pow_left₀ hp.le b _)
  have r : (N:ℝ) ≤ 2*K := by
    have x : (1:ℝ) ≤ U.card := by exact_mod_cast a
    have h := mul_le_mul_of_nonneg_left (mul_le_mul x w (by norm_num) (Nat.cast_nonneg _))
      (Nat.cast_nonneg (α:=ℝ) N)
    linarith only [g,h]
  exact le_trans (show N ≤ ⌈2*K⌉₊ by exact_mod_cast r.trans (Nat.le_ceil _)) (le_max_right _ _)

/-- Any closed high-density interval [Q,1] with 1/2<Q<1 already
detects unbounded alphabets. With bounded caps it places no restrictions
on the widths, even when they have arbitrarily different scales. -/
theorem aperture_tail_iff (hd : 1 ≤ d) (q : 1/2 < Q) (l : Q < 1)
    (s : ∀ k, m k ≤ n k) :
    (∃ C : ℝ, ∀ k, apertureTail (clusterPattern d (m k) (n k)) (N k) Q C) ↔
      ∃ M : ℕ, ∀ k, N k ≤ M := by
  constructor
  · rintro ⟨C,t⟩
    obtain ⟨M,u⟩ := aperture_tail_required q l C
    exact ⟨M,fun k => u _ _ _ _ _ _ _ (cluster_shape hd (s k)) (t k)⟩
  rintro ⟨M,t⟩
  obtain ⟨C,u⟩ := aperture_tail_upper d q (Nat.succ_pos M)
  exact ⟨C,fun k => u _ _ _ _ _ _ _ (cluster_shape hd (s k))
    (cluster_sizes _ _ _).1 ((t k).trans (Nat.le_succ _))⟩

end FormalResearch.Discrete.Paths.Fan
