import FormalResearch.Quantum.SevenInteger

/-!
# From 49 entries to the whole positive cone

Strict positivity on nonzero pairs is needed for the sharp
equality statement; a weak product lower bound is not enough.
-/

noncomputable section
namespace FormalResearch.Quantum.Renyi.Lower.Seven

open Six (Tile val colX colY tileInt val_X val_Y val_int val_num val_add val_sub val_neg val_mul val_pow)


def AxisLine (f : Offset → ℝ) : Prop :=
  ∀ x y a b, f ((x.scaled a).add (y.scaled b)) = a*f x + b*f y


variable {f : Offset → ℝ} {x y : Offset} {V W : Offset → Offset → ℝ}

theorem AxisLine.form (h : AxisLine f) (z : Offset) :
    f z = z.a*f (rod 0).out + (z.b*f (rod 1).out + (z.c*f (rod 2).out +
     (z.d*f (rod 3).out + (z.e*f (rod 4).out + (z.f*f (rod 5).out + z.g*f (rod 6).out))))) := by
  let fg := ((rod 5).out.scaled z.f).add ((rod 6).out.scaled z.g)
  let ef := ((rod 4).out.scaled z.e).add (fg.scaled 1)
  let df := ((rod 3).out.scaled z.d).add (ef.scaled 1)
  let cf := ((rod 2).out.scaled z.c).add (df.scaled 1)
  let bf := ((rod 1).out.scaled z.b).add (cf.scaled 1)
  have e : ((rod 0).out.scaled z.a).add (bf.scaled 1) = z := by
    simp [bf,cf,df,ef,fg,rod,Rod.out,Offset.add,Offset.scaled]
  nth_rw 1 [← e]
  unfold bf cf df ef fg
  rw [h,h,h,h,h,h]
  ring

theorem AxisLine.nonneg (h : AxisLine f) (a : ∀ i : ℕ, i ≤ 6 → 0 ≤ f (rod i).out)
    (b : x.Positive) : 0 ≤ f x := by
  rw [h.form]
  exact add_nonneg (mul_nonneg b.a (a _ (by decide)))
    (add_nonneg (mul_nonneg b.b (a _ (by decide)))
    (add_nonneg (mul_nonneg b.c (a _ (by decide)))
    (add_nonneg (mul_nonneg b.d (a _ (by decide)))
    (add_nonneg (mul_nonneg b.e (a _ (by decide))) (add_nonneg (mul_nonneg b.f (a _ (by decide)))
      (mul_nonneg b.g (a _ (by decide))))))))

theorem AxisLine.strict (h : AxisLine f) (a : ∀ i : ℕ, i ≤ 6 → 0 < f (rod i).out)
    (b : x.Positive) (d : x ≠ origin) : 0 < f x := by
  by_contra! e
  apply d
  rw [h.form] at e
  have p := mul_nonneg b.a (a 0 (by decide)).le
  have q := mul_nonneg b.b (a 1 (by decide)).le
  have r := mul_nonneg b.c (a 2 (by decide)).le
  have s := mul_nonneg b.d (a 3 (by decide)).le
  have t := mul_nonneg b.e (a 4 (by decide)).le
  have u := mul_nonneg b.f (a 5 (by decide)).le
  have w := mul_nonneg b.g (a 6 (by decide)).le
  have g : ∀ i : ℕ, i ≤ 6 → ∀ v : ℝ, 0 ≤ v → v * f (rod i).out ≤ 0 → v = 0 := by
    intro i hi v hv k
    exact le_antisymm (nonpos_of_mul_nonpos_left k (a i hi)) hv
  obtain ⟨j,k,l,m,n,o,w₁⟩ := b
  cases x
  simp only [origin,Offset.mk.injEq]
  exact ⟨g 0 (by decide) _ j (by linarith),g 1 (by decide) _ k (by linarith),
    g 2 (by decide) _ l (by linarith),g 3 (by decide) _ m (by linarith),
    g 4 (by decide) _ n (by linarith),g 5 (by decide) _ o (by linarith),
    g 6 (by decide) _ w₁ (by linarith)⟩

theorem LinearPair.minus (a : LinearPair V) (b : LinearPair W) :
    LinearPair (fun x y => V x y-W x y) := by
  constructor
  · intro x y z k l; rw [a.left,b.left]; ring
  · intro x y z k l; rw [a.right,b.right]; ring

theorem LinearPair.cone (a : LinearPair V)
    (b : ∀ i j : ℕ, i ≤ 6 → j ≤ 6 → 0 ≤ V (rod i).out (rod j).out)
    (f : x.Positive) (g : y.Positive) : 0 ≤ V x y := by
  apply AxisLine.nonneg (f:=fun p => V p y) (fun u v => a.left u v y) _ f
  intro i e
  exact AxisLine.nonneg (a.right _) (fun j hj => b i j e hj) g

theorem LinearPair.cone_strict (a : LinearPair V)
    (b : ∀ i j : ℕ, i ≤ 6 → j ≤ 6 → 0 < V (rod i).out (rod j).out)
    (f : x.Positive) (g : y.Positive) (e : x ≠ origin) (h : y ≠ origin) : 0 < V x y := by
  apply AxisLine.strict (f:=fun p => V p y) (fun u v => a.left u v y) _ f e
  intro i d
  exact AxisLine.strict (a.right _) (fun j hj => b i j d hj) g h

theorem LinearPair.partner (f : LinearPair V) (w : ℝ) : LinearPair (Seven.partner V w) := by
  constructor
  · intro x y z a b
    rw [Seven.partner,spin_add,spin_scaled,spin_scaled,f.left]
    simp only [Seven.partner,score,Offset.add,Offset.scaled]
    ring
  · intro x y z a b
    rw [Seven.partner,spin_add,spin_scaled,spin_scaled,f.right,score_linear]
    simp only [Seven.partner,Offset.add,Offset.scaled]
    ring


end FormalResearch.Quantum.Renyi.Lower.Seven
