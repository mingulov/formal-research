import FormalResearch.Discrete.FanGameContrast

/-!
# From real degree thresholds to integral margins
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u : ℕ}

/-! ### Exact unweighted degrees and both edge counts -/
section Counts

def cutRow (R : (Fin 2 → V) → Prop) (x : V) :=
  (univ.filter (fun y => R (sides x y))).card

def cutCol (R : (Fin 2 → V) → Prop) (y : V) :=
  (univ.filter (fun x => R (sides x y))).card

def cutArea (R : (Fin 2 → V) → Prop) := ∑ x, cutRow R x

theorem cut_area (R : (Fin 2 → V) → Prop) : cutArea R = ∑ y, cutCol R y := by
  have g (F : V → Prop) : (univ.filter F).card = ∑ i, if F i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  simp only [cutArea,cutRow,cutCol,g]
  exact sum_comm

variable [Nonempty V]

theorem cut_row (R : (Fin 2 → V) → Prop) (x : V) :
    brushRow R (gamePrior V 0) x = (cutRow R x:ℝ) / Fintype.card V := by
  change (uniform V).mass (fun y => R (sides x y)) = _
  rw [mass_uniform,Fintype.card_subtype]
  rfl

theorem cut_col (R : (Fin 2 → V) → Prop) (y : V) :
    brushCol R (gamePrior V 1) y = (cutCol R y:ℝ) / Fintype.card V := by
  change (uniform V).mass (fun x => R (sides x y)) = _
  rw [mass_uniform,Fintype.card_subtype]
  rfl

theorem cut_density (R : (Fin 2 → V) → Prop) :
    Paths.density (gamePrior V) R = (cutArea R:ℝ) / (Fintype.card V:ℝ)^2 := by
  rw [← (brush_means _ _).1,Law.av]
  simp only [cut_row,cutArea,Nat.cast_sum]
  simp only [gamePrior,uniform,← mul_sum,← sum_div]
  ring

theorem cut_free (R : (Fin 2 → V) → Prop) (P : ℝ) (a : ℕ) :
    gameFree (gamePrior V) R P a ↔
      ∃ x y, R (sides x y) ∧ (Fintype.card V:ℝ)*P^a ≤ cutRow R x ∧
        (Fintype.card V:ℝ)*P ≤ cutCol R y := by
  have u (x : V) (i : Fin 2) : 0 < (gamePrior V i).p x := by
    change 0 < (Fintype.card V:ℝ)⁻¹
    positivity
  simp only [gameFree,cut_row,cut_col,le_div_iff₀ (by positivity : (0:ℝ) < Fintype.card V),
    u,true_and,mul_comm _ (Fintype.card V:ℝ)]

end Counts

/-! ### The rectangular cuts forced by a missing free edge -/
section Grid

/-- The two inequalities charge the same cells, first by columns, then
by rows. Initially k counts deficient rows and t counts high columns.
If k+l<n the crossed cut permits enlarging the parameter k to n−l.
This is a numerical relaxation, not a relabeling of any fixed table. -/
structure CutGrid (n e l s k t : ℕ) : Prop where
  left : k ≤ n
  right : t ≤ n
  many : l+1 ≤ k
  high : 1 ≤ t
  cols : e ≤ t*k+(n-t)*l
  rows : e ≤ k*s+(n-k)*(n-t)
  wide : n ≤ k+l

theorem cut_split (f : V → ℕ) (B : Finset V) (l s : ℕ)
    (u : ∀ i ∈ B, f i ≤ l) (v : ∀ i ∉ B, f i ≤ s) :
    ∑ i, f i ≤ B.card*l+(Fintype.card V-B.card)*s := by
  rw [← sum_add_sum_compl B]
  refine add_le_add ?_ ?_
  · simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=B) (fun i h => u i h)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,card_compl] using
    sum_le_sum (s:=Bᶜ) (fun i h => v i (mem_compl.mp h))

theorem cut_cross (bad : Finset V) (small : ∀ x ∈ bad, cutRow R x ≤ s)
    (gap : ∀ x y, R (sides x y) → l < cutCol R y → x ∈ bad) :
    cutArea R ≤ bad.card*s+(Fintype.card V-(univ.filter (fun y => l < cutCol R y)).card)*l := by
  let T := univ.filter (fun y => l < cutCol R y)
  let C := fun y => ((badᶜ).filter (fun x => R (sides x y))).card
  have g (S : Finset V) (F : V → Prop) :
      (S.filter F).card = ∑ i ∈ S, if F i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  rw [cutArea,← sum_add_sum_compl bad]
  refine add_le_add ?_ ?_
  · simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using
      sum_le_sum (s:=bad) (fun i h => small i h)
  have b := cut_split C T 0 l (by
    intro y hy
    have e : (badᶜ).filter (fun x => R (sides x y)) = ∅ := by
      ext x
      simp only [mem_filter,mem_compl,notMem_empty,iff_false]
      exact fun h => h.1 (gap x y h.2 (mem_filter.mp hy).2)
    simp [C,e]) (by
    intro y hy
    have u : cutCol R y ≤ l :=
      le_of_not_gt (fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact le_trans (card_le_card fun x h => mem_filter.mpr
      ⟨mem_univ x,(mem_filter.mp h).2⟩) u)
  rw [mul_zero,zero_add] at b
  refine le_trans ?_ b
  simp only [C,cutRow,g]
  exact le_of_eq sum_comm

theorem cut_masks (e : ℕ) (area : cutArea R = e)
    (size : Fintype.card V = n) (ls : n*l < e)
    (bad : Finset V) (small : ∀ x ∈ bad, cutRow R x ≤ s)
    (gap : ∀ x y, R (sides x y) → l < cutCol R y → x ∈ bad) :
    ∃ k t, CutGrid n e l s k t := by
  let T := univ.filter (fun y => l < cutCol R y)
  have a : bad.card ≤ n := size ▸ card_le_univ _
  have b : T.card ≤ n := size ▸ card_le_univ _
  have c : e ≤ T.card*bad.card+(n-T.card)*l := by
    rw [← area,cut_area,← size]
    refine cut_split _ T _ _ ?_ ?_
    · intro y h
      exact card_le_card fun x u => gap x y (mem_filter.mp u).2 (mem_filter.mp h).2
    intro y h
    exact (le_or_gt (cutCol R y) l).resolve_right fun p => h (mem_filter.mpr ⟨mem_univ _,p⟩)
  have w : e ≤ bad.card*s+(n-bad.card)*(n-T.card) := by
    rw [← area,← size,cutArea]
    refine cut_split _ bad _ _ small ?_
    intro x h
    rw [← card_compl]
    exact card_le_card fun y u => mem_compl.mpr fun v =>
      h (gap x y (mem_filter.mp u).2 (mem_filter.mp v).2)
  have d : l+1 ≤ bad.card := by
    by_contra! f
    have p := c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left T.card
      (show bad.card ≤ l by omega)) _)
    rw [← add_mul,Nat.add_sub_of_le b] at p
    exact ls.not_ge p
  have i : 1 ≤ T.card := by
    by_contra! f
    rw [show T.card = 0 by omega,zero_mul,zero_add,Nat.sub_zero] at c
    exact ls.not_ge c
  rcases le_or_gt n (bad.card+l) with f|f
  · exact ⟨_,_,a,b,d,i,c,w,f⟩
  have m : bad.card ≤ n-l := by omega
  have z := cut_cross bad small gap
  rw [size,area] at z
  refine ⟨n-l,T.card,by omega,b,d.trans m,i,
    c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ m) _),?_,by omega⟩
  rw [show n-(n-l)=l by omega,mul_comm l (n-T.card)]
  exact z.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ m) _)

end Grid

/-! ### From real degree thresholds to integral margins -/
section Margins

def cutFloor (n e a : ℕ) := (e^a - 1) / n^(2*a-1)

theorem cut_floor_one (n e : ℕ) : cutFloor n e 1 = (e-1)/n := by simp [cutFloor]

theorem cut_floor (nn : 1 ≤ n) (ne : 1 ≤ e) (na : 1 ≤ a)
    (q : P = (e:ℝ)/(n:ℝ)^2) :
    r ≤ cutFloor n e a ↔ (r:ℝ) < n*P^a := by
  have v : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from nn)
  have w : 0 < e^a := pow_pos ne _
  rw [cutFloor,Nat.le_div_iff_mul_le (pow_pos nn _)]
  have i : r*n^(2*a-1) ≤ e^a-1 ↔ r*n^(2*a-1) < e^a := by omega
  rw [i,q,div_pow,← pow_mul,← mul_div_assoc,lt_div_iff₀ (by positivity)]
  have f : 2*a = (2*a-1)+1 := by omega
  have g : (n:ℝ)^(2*a) = (n:ℝ)^(2*a-1)*(n:ℝ) :=
    (congrArg (fun i => (n:ℝ)^i) f).trans (pow_succ _ _)
  rw [g,mul_comm (n:ℝ) ((e:ℝ)^a),← mul_assoc,mul_lt_mul_iff_left₀ v]
  norm_cast

theorem cut_grid [Nonempty V] (size : Fintype.card V = n) (area : cutArea R = e)
    (q : Paths.density (gamePrior V) R = P) (hp : 0 < P)
    (v : ¬ gameFree (gamePrior V) R P a)
    (small : ∀ r : ℕ, (r:ℝ) < n*P^a → r ≤ s) :
    ∃ k t, CutGrid n e ((e-1)/n) s k t := by
  have nn : 1 ≤ n := size ▸ Fintype.card_pos
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from nn)
  have f := q.symm.trans (cut_density R)
  rw [size,area] at f
  have ne : 1 ≤ e := by
    by_contra! h
    rw [show e=0 by omega,Nat.cast_zero,zero_div] at f
    exact hp.ne f.symm
  have l : n*((e-1)/n) < e := by
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  let B := univ.filter (fun x => (cutRow R x:ℝ) < n*P^a)
  refine cut_masks e area size l B (fun x u => small _ (mem_filter.mp u).2) ?_
  intro x y u w
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! z
  apply v
  rw [cut_free,size]
  refine ⟨x,y,u,z,?_⟩
  by_contra! d
  have j := (cut_floor nn ne (a:=1) (by decide) f (r:=cutCol R y)).mpr (by simpa using d)
  rw [cut_floor_one] at j
  exact w.not_ge j

end Margins

end FormalResearch.Discrete.Paths.Fan
