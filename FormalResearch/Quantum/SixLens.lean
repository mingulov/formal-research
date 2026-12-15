import FormalResearch.Quantum.SixCard

/-!
# Two moving charts on one triangle

Dehomogenize with p=1, q=x, w=y. Here p=(1−t)/(19/25)\nbefore rescaling, so this is valid even on the seam t=k.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Six


def leftX := (1 : Tile)
def leftY := colX + colY
def rightX := 1 + colX
def rightY := colY

structure Lens where
  t : ℝ
  v : ℝ
  k : ℝ
  s : ℝ
  x : ℝ
  y : ℝ
  fst : Pair t v
  snd : Pair k s
  hx : 0 ≤ x
  hy : 0 < y
  left : ChartData t v x y leftX leftY
  right : ChartData k s x y rightX rightY

def makeLens {t v k s : ℝ} (p : Pair t v) (q : Pair k s)
    (a : midpoint < k) (b : k ≤ t) (c : t < 1) : Lens := by
  let x := (t-k)/(1-t)
  let y := (k-6/25)/(1-t)
  have f : 0 < 1-t := sub_pos.mpr c
  have g : 0 < k-6/25 := by linarith [middle.lo]
  have hx : 0 ≤ x := div_nonneg (by linarith) f.le
  have hy : 0 < y := div_pos g f
  refine ⟨t,v,k,s,x,y,p,q,hx,hy,?_,?_⟩
  · have l : val x y leftY = x+y := rfl
    apply chart_data (by rw [l]; positivity) _ p
    have d : val x y leftX = 1 := by rw [leftX,val_num]; norm_num
    have e : (x+y)*(1-t) = t-6/25 := by
      unfold x y
      rw [add_mul,div_mul_cancel₀ _ f.ne',div_mul_cancel₀ _ f.ne']
      ring
    rw [d,l,show 1/(x+y) = chartAt t from
      (div_eq_div_iff (by positivity) (show t-6/25 ≠ 0 by linarith)).mpr (by linarith)]
    exact chart_range (a.trans_le b) c
  · have l : val x y rightY = y := rfl
    apply chart_data (by rw [l]; exact hy) _ q
    have d : val x y rightX = 1+x := by rw [rightX,val_add,val_num,val_X]; norm_num
    have e : (1+x)*(1-t) = 1-k := by
      unfold x
      rw [add_mul,div_mul_cancel₀ _ f.ne']
      ring
    have u : y*(1-t) = k-6/25 := div_mul_cancel₀ _ f.ne'
    rw [d,l,show (1+x)/y = chartAt k from
      (div_eq_div_iff hy.ne' g.ne').mpr (by rw [← u,← e]; ring)]
    exact chart_range a (b.trans_lt c)

def Lens.span (l : Lens) := 1+l.x+l.y
def Lens.budget (l : Lens) := (2+l.x)/(1500000*l.span)

theorem Lens.span_pos (l : Lens) : 0 < l.span := by
  unfold span
  linarith [l.hx,l.hy]

theorem Lens.budget_pos (l : Lens) : 0 < l.budget :=
  div_pos (by linarith [l.hx]) (mul_pos (by norm_num) l.span_pos)

theorem Lens.budget_eq (l : Lens) : l.budget*(1500000*l.span) = 2+l.x :=
  div_mul_cancel₀ _ (mul_pos (by norm_num : (0:ℝ) < 1500000) l.span_pos).ne'


end FormalResearch.Quantum.Renyi.Lower.Six
