import FormalResearch.Discrete.FanApertureTable

/-!
# A single area constant works at every alphabet size
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem aperture_tables (n : 0 < θ) (l : θ < 1) :
    ∃ r : ℕ, ∀ (m : ℕ) [NeZero m], ∃ f : FiniteTable m,
      θ ≤ finiteMean m f ∧ apertureThin r f := by
  obtain ⟨α,u,v⟩ := exists_between l
  let q := coin α (n.trans u).le v.le
  have w := (tendsto_pow_atTop_nhds_zero_of_lt_one (n.trans u).le v).const_mul 4
  rw [mul_zero] at w
  obtain ⟨r,b⟩ := (w.eventually (gt_mem_nhds (sub_pos.mpr u))).exists
  exact ⟨r,fun m _ => aperture_select r q n.le b⟩

theorem aperture_rich (hp : 0 < P) (h₀ : P < h) :
    ∃ (ε : ℝ) (r : ℕ), 0 < ε ∧ ∀ (m : ℕ) [NeZero m],
      ∃ f : FiniteTable m, P*(1+ε) ≤ h*finiteMean m f ∧ apertureThin r f := by
  have n := hp.trans h₀
  obtain ⟨θ,b,l⟩ := exists_between ((div_lt_one n).mpr h₀)
  have v := (div_lt_iff₀ n).mp b
  obtain ⟨r,u⟩ := aperture_tables ((div_pos hp n).trans b) l
  refine ⟨(θ*h-P)/P,r,div_pos (sub_pos.mpr v) hp,?_⟩
  intro m _
  obtain ⟨f,g,t⟩ := u m
  refine ⟨f,?_,t⟩
  rw [mul_add,mul_one,mul_div_cancel₀ _ hp.ne']
  linarith only [mul_le_mul_of_nonneg_left g n.le]

variable {m r : ℕ} [NeZero m] {f : FiniteTable m}
variable {G Y : FiniteLetter m → Prop} {q v : Law (Fin 3)}

def apertureRows (G : FiniteLetter m → Prop) :=
  univ.filter fun k => ∃ s, G (s,k)

def apertureCols (Y : FiniteLetter m → Prop) :=
  univ.filter fun k => Y (0,k)

theorem aperture_rows (q : Law (Fin 3)) (G : FiniteLetter m → Prop) :
    (finiteSplit m q).mass G ≤ ((apertureRows G).card:ℝ)/m := by
  have e := finite_product q (fun _ => True) (apertureRows G)
  rw [show q.mass (fun _ => True) = 1 by simp [Law.mass,Law.av_const],one_mul] at e
  refine le_trans ?_ e.le
  exact Law.mass_le _ fun z h => ⟨trivial,mem_filter.mpr ⟨mem_univ _,z.1,h⟩⟩

theorem aperture_cols (b : ∀ y, 0 < (finiteSplit m v).p y → Y y → y.1 = 0) :
    (finiteSplit m v).mass Y ≤ v.p 0 * (((apertureCols Y).card:ℝ)/m) := by
  have e := finite_product v (fun x => x = 0) (apertureCols Y)
  rw [Law.mass_single] at e
  refine le_trans ?_ e.le
  apply permit_mass
  rintro ⟨s,k⟩ n h
  have z : s = 0 := b _ n h
  subst s
  exact ⟨rfl,mem_filter.mpr ⟨mem_univ _,h⟩⟩

end FormalResearch.Discrete.Paths.Fan
