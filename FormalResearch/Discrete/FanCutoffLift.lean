import FormalResearch.Discrete.FanCutoffCapacity

/-!
# Integral table construction as a uniform game instance
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u m c x y : ℕ} {F G : Finset (ℕ × ℕ)}

def cutRelation (n : ℕ) (F : Finset (ℕ × ℕ)) (z : Fin 2 → Fin n) :=
  ((z 1).val,(z 0).val) ∈ F

def cutFits (n : ℕ) (F : Finset (ℕ × ℕ)) :=
  ∀ x y, (x,y) ∈ F → x<n ∧ y<n

theorem cut_lift_row (p : cutFits n F) (x : Fin n) :
    cutRow (cutRelation n F) x = cutRows F x.val := by
  refine card_bij (fun y _ => (x.val,y.val))
    (fun y h => mem_filter.mpr ⟨(mem_filter.mp h).2,rfl⟩)
    (fun _ _ _ _ d => Fin.ext (congrArg Prod.snd d)) ?_
  rintro ⟨i,j⟩ h
  obtain ⟨t,v⟩ := mem_filter.mp h
  change i=x.val at v
  subst i
  exact ⟨⟨j,(p _ _ t).2⟩,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩

theorem cut_lift_col (p : cutFits n F) (y : Fin n) :
    cutCol (cutRelation n F) y = cutCols F y.val := by
  refine card_bij (fun x _ => (x.val,y.val))
    (fun x h => mem_filter.mpr ⟨(mem_filter.mp h).2,rfl⟩)
    (fun _ _ _ _ d => Fin.ext (congrArg Prod.fst d)) ?_
  rintro ⟨i,j⟩ h
  obtain ⟨t,v⟩ := mem_filter.mp h
  change j=y.val at v
  subst j
  exact ⟨⟨i,(p _ _ t).1⟩,mem_filter.mpr ⟨mem_univ _,t⟩,rfl⟩

theorem cut_lift_area (p : cutFits n F) :
    cutArea (cutRelation n F) = F.card := by
  simp only [cutArea,cut_lift_row p]
  rw [Fin.sum_univ_eq_sum_range (cutRows F)]
  unfold cutRows
  rw [sum_card_fiberwise_eq_card_filter F (range n) Prod.fst,
    filter_eq_self.mpr (fun z u => mem_range.mpr (p _ _ u).1)]

theorem cut_lift [NeZero n] (nn : 1 ≤ n) (ne : 1 ≤ e) (v : 1 ≤ a)
    (g : P = (e:ℝ)/(n:ℝ)^2) (hp : 0 < P) (pl : P ≤ 1)
    (h : CutGrid n e ((e-1)/n) (cutFloor n e a) k t) :
    ∃ R, Paths.density (gamePrior (Fin n)) R = P ∧
      ¬ gameFree (gamePrior (Fin n)) R P a := by
  have f := (cut_floor nn ne v g).mp (le_refl (cutFloor n e a))
  have z : cutFloor n e a ≤ n := by
    have q := f.le.trans
      (mul_le_mul_of_nonneg_left (pow_le_one₀ hp.le pl) (Nat.cast_nonneg _))
    rw [mul_one] at q
    exact_mod_cast q
  obtain ⟨F,d,w⟩ := cut_construct h z
  have p : cutFits n F := fun x y u => ⟨(w x y u).1,(w x y u).2.1⟩
  refine ⟨cutRelation n F,?_,?_⟩
  · rw [cut_density,cut_lift_area p,d,Fintype.card_fin,g]
  rw [cut_free,Fintype.card_fin]
  rintro ⟨x,y,i,b,c⟩
  rw [cut_lift_row p] at b
  rw [cut_lift_col p] at c
  rcases (w x.val y.val i).2.2 with u|u
  · exact b.not_gt ((cut_floor nn ne v g).mp u)
  rw [← cut_floor_one] at u
  have j := (cut_floor nn ne (a:=1) (by decide) g).mp u
  rw [pow_one] at j
  exact c.not_gt j

end FormalResearch.Discrete.Paths.Fan
