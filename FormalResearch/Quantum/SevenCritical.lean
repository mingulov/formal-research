import FormalResearch.Quantum.SevenPinned

/-!
# The two extremal offsets

When both widths are positive, the direct pair of profiles must
lie on the direct curve, except for simultaneous reflection on the seam.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)

variable {x y : Offset} {t v k s i j : ℝ}

theorem first_charge (a : 2*|i| ≤ x.f+x.g) (b : 16*|j| ≤ y.f+y.g) :
    0 ≤ pay x y + 7*i*j := by
  have g := mul_le_mul a b (by positivity) (le_trans (by positivity) a)
  have f := neg_le_abs (i*j)
  rw [abs_mul] at f
  unfold pay
  linarith only [g,f]

theorem second_charge (a : 16*|i| ≤ x.f+x.g) (b : 2*|j| ≤ y.f+y.g) :
    0 ≤ pay x y + 7*i*j := by
  have g := first_charge b a
  unfold pay at g ⊢
  linarith only [g]

theorem direct_c (t v : ℝ) (a : 0 < width t) :
    0 < (reflect origin t v).c := by
  simp [reflect,origin,spin,tip,Offset.add,Offset.scaled]
  exact a

theorem reflected_c (p : Pair t v) (a : 0 < width t)
    (e : reflect x t v = origin) : 0 < x.c := by
  have f := congrArg Offset.c (p.reflect_spin x)
  rw [e] at f
  simp only [spin,origin,Offset.scaled,Offset.add,cap,tip] at f
  linarith only [f,mul_pos a p.ratio_pos]

theorem Lens.equality (l : Lens) (a : Tangent x l.t) (b : Tangent y l.s)
    (c : Tangent (reflect x l.t l.v) l.v) (d : Tangent (reflect y l.s l.k) l.k)
    (g : 2*|i| ≤ x.f+x.g) (h : 2*|j| ≤ y.f+y.g)
    (m : 16*|i| ≤ (reflect x l.t l.v).f+(reflect x l.t l.v).g)
    (n : 16*|j| ≤ (reflect y l.s l.k).f+(reflect y l.s l.k).g)
    (u : 0 < width l.t) (w : 0 < width l.s) (z : l.k ≤ l.t)
    (e : (spread x l.t i).inner (spread y l.s j) = Seven.h (l.t*l.s)) :
    x = origin ∧ y = origin ∨
    l.t = l.k ∧ reflect x l.t l.v = origin ∧ reflect y l.s l.k = origin := by
  have f := (baseline_margins l).decompose l.snd x y i j
  rw [e,sub_self] at f
  have left : pay x (reflect y l.s l.k) ≤ rotated l x (reflect y l.s l.k) :=
    l.crosses.left_pay _ _ a d
  have right := l.crosses.right_pay _ _ c b
  have a₀ := first_charge g n
  have b₀ := second_charge m h
  have k₀ := mul_nonneg (mul_nonneg (l.fst.wedge_nn l.snd z) a.positive.c) b.positive.c
  unfold rotated at left
  by_cases hx : x = origin
  · left
    refine ⟨hx,?_⟩
    by_contra hy
    have cp : 0 < (reflect x l.t l.v).c := by rw [hx]; exact direct_c _ _ u
    have q := baseline_first l c b cp hy
    linarith only [a₀,b₀,k₀,left,f,q]
  right
  have ey : reflect y l.s l.k = origin := by
    by_contra hy
    have q := rotated_positive l a d hx hy
    unfold rotated at q
    linarith only [a₀,b₀,k₀,right,f,q]
  have cy := reflected_c l.snd.flip w ey
  have ex : reflect x l.t l.v = origin := by
    by_contra h₁
    have q := baseline_last l c b h₁ cy
    linarith only [a₀,b₀,k₀,left,f,q]
  have cx := reflected_c l.fst u ex
  refine ⟨?_,ex,ey⟩
  rcases z.eq_or_lt with r|r
  · exact r.symm
  have q := mul_pos (mul_pos (l.fst.wedge_pos l.snd r) cx) cy
  linarith only [a₀,b₀,right,left,f,q]


end FormalResearch.Quantum.Renyi.Lower.Seven
