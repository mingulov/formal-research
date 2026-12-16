import FormalResearch.Discrete.FanSpreadOne

/-!
# Finite weighted supports, thresholds and intersections
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {q : Law V} {M : ℕ} {X Y : V → Prop} {f : V → ℝ}

theorem spread_support (h : q.mass X = 1) {x : V} (n : 0 < q.p x) : X x := by
  by_contra v
  have g : q.mass (fun y => y = x) ≤ q.mass (fun y => ¬ X y) :=
    Law.mass_le _ fun y s => s.symm ▸ v
  rw [Law.mass_single,mass_compl,h,sub_self] at g
  exact n.not_ge g

theorem spread_unity (r : ClusterRows A U W J i j)
    (e : Paths.density p R = 1) (c : 0 ≤ K) : Spread A p R (exp K) := by
  refine spread_flat r zero_lt_one e le_rfl le_rfl
    (X:=fun _ => True) (Y:=fun _ => True) (by simp [Law.mass,Law.av_const])
    (by simp [Law.mass,Law.av_const]) ?_ (by simpa using c)
  intro s t a b _ _
  refine spread_support (show (block p).mass R = 1 from e) (x:=sides s t) ?_
  change 0 < ∏ k : Fin 2, (p k).p (sides s t k)
  rw [Fin.prod_univ_two]
  exact mul_pos b a

theorem spread_max (size : Fintype.card V ≤ M) (h : 0 < q.mass X) :
    ∃ x, X x ∧ q.mass X ≤ (M:ℝ)*q.p x := by
  have n : (univ.filter X).Nonempty := by
    by_contra g
    have v : ∀ x, ¬X x := fun x a => g ⟨x,mem_filter.mpr ⟨mem_univ _,a⟩⟩
    exact h.ne' (q.mass_empty v)
  obtain ⟨x,hx,g⟩ := exists_max_image _ q.p n
  refine ⟨x,(mem_filter.mp hx).2,?_⟩
  have u : (univ.filter X).card ≤ M := (card_le_univ _).trans size
  have b := sum_le_card_nsmul _ q.p (q.p x) g
  rw [nsmul_eq_mul] at b
  rw [Law.mass,Law.av]
  simp only [mul_ite,mul_one,mul_zero,← sum_filter]
  exact b.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast u) (q.nn x))

theorem spread_average (e : q.av f = P) (h : ∀ x, f x ≤ 1) (u : ℝ) :
    P-u ≤ (1-u)*q.mass (fun x => u ≤ f x) := by
  rw [← e,Law.mass,← Law.av_scale]
  conv_lhs => rhs; rw [← q.av_const u]
  rw [← Law.av_sub]
  apply Law.av_le
  intro x
  split <;> linarith [h x]

theorem spread_overlap (q : Law V) (X Y : V → Prop) :
    q.mass X+q.mass Y-1 ≤ q.mass (fun s => X s ∧ Y s) := by
  rw [Law.mass,Law.mass,Law.mass,← Law.av_add]
  conv_lhs => rhs; rw [← q.av_const 1]
  rw [← Law.av_sub]
  apply Law.av_le
  intro x
  by_cases a : X x <;> by_cases b : Y x <;> norm_num [a,b]

end FormalResearch.Discrete.Paths.Fan
