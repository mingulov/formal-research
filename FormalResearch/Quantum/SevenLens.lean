import FormalResearch.Quantum.SevenCard

/-!
# Two charts on the full bias triangle

Put z=4t/(1+3t), w=4k/(1+3k). The unnormalized barycentric
coordinates are (1,x,y), where x=(z−w)/(1−z), y=w/(1−z).
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)

def leftX := colX+colY
def leftY := (1 : Tile)
def rightX := colY
def rightY := 1+colX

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
  hy : 0 ≤ y
  floor : 6 ≤ 5*(x+y)
  left : ChartData t v x y leftX leftY
  right : ChartData k s x y rightX rightY

def makeLens {t v k s : ℝ} (p : Pair t v) (q : Pair k s)
    (a : 3/13 ≤ t) (b : k ≤ t) (c : t < 1) : Lens := by
  let x := 4*(t-k)/((1-t)*(1+3*k))
  let y := 4*k*(1+3*t)/((1-t)*(1+3*k))
  have g : 0 < 1-t := sub_pos.mpr c
  have f : 0 < 1-k := sub_pos.mpr (b.trans_lt c)
  have kt := q.x0
  have tt := p.x0
  have hx : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have hy : 0 ≤ y := by unfold y; positivity
  have i : x+y = chartAt t := by
    unfold x y chartAt
    field_simp
    ring
  have j : y/(1+x) = chartAt k := by
    apply (div_eq_iff (by positivity : 1+x ≠ 0)).mpr
    unfold x y chartAt
    field_simp
    ring
  refine ⟨t,v,k,s,x,y,p,q,hx,hy,?_,?_,?_⟩
  · have e := show chartAt t*(1-t) = 4*t from div_mul_cancel₀ _ g.ne'
    rw [i]
    apply le_of_mul_le_mul_right _ g
    linarith only [e,a]
  · have d : val x y leftY = 1 := by rw [leftY,val_num]; norm_num
    apply chart_data (by rw [d]; norm_num) _ p
    rw [d,div_one,show val x y leftX = x+y from rfl,i]
    exact chart_range tt c
  · have d : val x y rightY = 1+x := by rw [rightY,val_add,val_num,val_X]; norm_num
    apply chart_data (by rw [d]; positivity) _ q
    rw [d,show val x y rightX = y from rfl,j]
    exact chart_range kt (b.trans_lt c)

def Lens.span (l : Lens) := 1+l.x+l.y
def Lens.charge (l : Lens) (low : Bool) :=
  if low then 2+l.x else l.x+2*l.y-1
def Lens.allowance (l : Lens) := min (l.charge true) (3*l.charge false)
def Lens.budget (l : Lens) := l.allowance/(500000000*l.span)

theorem Lens.span_pos (l : Lens) : 0 < l.span := by
  unfold span
  linarith [l.hx,l.hy]

theorem Lens.charge_pos (l : Lens) (low : Bool) : 0 < l.charge low := by
  cases low <;> simp only [charge,Bool.false_eq_true,↓reduceIte] <;> linarith [l.floor,l.hx,l.hy]

theorem Lens.budget_pos (l : Lens) : 0 < l.budget :=
  div_pos (lt_min (l.charge_pos true) (mul_pos (by norm_num) (l.charge_pos false)))
    (mul_pos (by norm_num) l.span_pos)

theorem Lens.budget_eq (l : Lens) : l.budget*(500000000*l.span) = l.allowance :=
  div_mul_cancel₀ _ (mul_pos (by norm_num : (0:ℝ) < 500000000) l.span_pos).ne'

theorem Lens.allowance_bound (l : Lens) (low : Bool) :
    l.allowance ≤ 3*l.charge low := by
  cases low
  · exact min_le_right _ _
  · exact (min_le_left _ _).trans (by linarith [l.charge_pos true])

theorem Lens.spend (l : Lens) {p q : ℝ} (a : p+q=l.span) (b : 0 ≤ p) (d : 0 ≤ q) (c : q ≤ 2+l.x) :
    p*q ≤ l.allowance*l.span := by
  rw [← div_le_iff₀ l.span_pos]
  unfold allowance
  apply le_min
  · rw [div_le_iff₀ l.span_pos]
    have w : 0 ≤ 2+l.x := by linarith [l.hx]
    have z : p ≤ l.span := by linarith
    rw [mul_comm p q]
    exact mul_le_mul c z b w
  · rw [div_le_iff₀ l.span_pos]
    have u : l.span ≤ 12*l.charge false := by
      simp only [span,charge,Bool.false_eq_true,↓reduceIte]
      linarith only [l.floor,l.hy]
    have d := mul_le_mul_of_nonneg_right u l.span_pos.le
    rw [← a] at d ⊢
    linarith only [d,sq_nonneg (p-q)]


end FormalResearch.Quantum.Renyi.Lower.Seven
