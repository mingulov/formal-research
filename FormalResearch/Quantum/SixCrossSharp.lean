import FormalResearch.Quantum.SixFull

/-!
# Interior equality in the crossing domain

Use strict positivity of U−G and the separate wedge term. The reflected alternative survives only on the seam.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six
open FormalResearch.Quantum.Erasure Matrix Real
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A B P Q : Sq ι} {N E R S : Sq κ}


variable {t v k s p q r : ℝ}

theorem Pair.full_c (a : Pair t v) (g : 0 < t) (h : t < 1)
    (Y : Offset) (e : Six.reflect Y t v = origin) : 0 < Y.c := by
  have f := congrArg Offset.c (a.reflect_spin Y)
  rw [e] at f
  simp only [origin,spin,Offset.add,Offset.scaled,cap,tip] at f
  have d := mul_pos a.ratio_pos (mul_pos g (sub_pos.mpr h))
  unfold width at f
  linarith

theorem Lens.either (l : Lens) (a : l.k ≤ l.t) (g : 0 < l.s) (i : l.s < 1)
    {X Y : Offset} (f : Tangent X l.t) (w' : Tangent (reflect X l.t l.v) l.v)
    (b : Tangent Y l.s) (c : Tangent (reflect Y l.s l.k) l.k)
    (e : h (l.t*l.s) = (spread X l.t).inner (spread Y l.s)) :
    X.c = 0 ∨ l.k = l.t ∧ reflect Y l.s l.k = origin := by
  have r := (baseline_margins l).decompose l.snd X Y
  rw [e,sub_self] at r
  have w := (l.crosses.2.2 _ _ w' b)
  have z := mul_nonneg (mul_nonneg (l.fst.wedge_nn l.snd a) f.positive.c) b.positive.c
  rcases f.positive.c.eq_or_lt with d|d
  · exact Or.inl d.symm
  have j : X ≠ origin := by intro k; rw [k] at d; exact (lt_irrefl _) d
  have y : reflect Y l.s l.k = origin := by
    by_contra m
    have u := rotated_positive l f c j m
    unfold rotated at u
    linarith
  refine Or.inr ⟨?_,y⟩
  apply a.eq_or_lt.resolve_right
  intro t
  have u := l.crosses.2.1 _ _ f c
  have m := mul_pos (mul_pos (l.fst.wedge_pos l.snd t) d) (l.snd.flip.full_c g i Y y)
  linarith

def EitherType (A B : Sq ι) (N E : Sq κ) (p q : ℝ) :=
  Commute A B ∨ Commute N E ∨ p*q=32 ∧
    (Commute (dualA A B p) (dualB A B p) ∨ Commute (dualA N E q) (dualB N E q))

theorem EitherType.swap (a : EitherType A B N E p q) : EitherType N E A B q p := by
  unfold EitherType at *
  rw [mul_comm q p]
  tauto

theorem Joint.cross_type (u : Joint A B N E r) (a : Side A B (h t)) (b : Side N E (h s))
    (p : Pair t v) (q : Pair k s) (i : k ≤ t) (d : midpoint < k)
    (g : 0 < s) (m : s < 1) (j : t < 1) (e : r = h (t*s)) :
    EitherType A B N E (h t) (h s) := by
  obtain ⟨x,x'⟩ := a.both p
  obtain ⟨y,y'⟩ := b.both q.flip
  have z : h (t*s) = (spread (delta (portrait A B) t) t).inner
      (spread (delta (portrait N E) s) s) := by
    rw [delta_recover _ _ a.norm a.portrait_cost,delta_recover _ _ b.norm b.portrait_cost,
      u.portrait_inner a b,e]
  rcases (makeLens p q d i j).either i g m x x' y y' z with r|⟨r,h⟩
  · exact Or.inl (a.comm_c (sub_eq_zero.mp r))
  have eq : k = t := r
  have kx : reflect (delta (portrait N E) s) s k = origin := h
  refine Or.inr (Or.inr ⟨by rw [← eq]; exact q.eq,Or.inr ?_⟩)
  rw [← b.reflect q.flip] at kx
  have k1 := congrArg Offset.d kx
  exact b.dual.comm_d ((mul_eq_zero.mp k1).resolve_left (h_pos q.y0).ne')


end FormalResearch.Quantum.Renyi.Lower.Six
