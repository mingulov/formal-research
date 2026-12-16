import FormalResearch.Discrete.FanSpreadFinite

/-!
# Cross-compatible cells of a supported law
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type}

/-- Earlier and later coordinates can come from different draws in the cell. -/
def permitCross (A : Pattern 2 I E) (R : (Fin 2 → V) → Prop)
    (μ : Law (Assignment 2 I V)) (H : Assignment 2 I V → Prop) :=
  ∀ z z', 0 < μ.p z → H z → 0 < μ.p z' → H z' →
    ∀ k l, k ∈ parents A l → R (sides (z 1 k) (z' 0 l))

def permitPay (A : Pattern 2 I E) (p : Fin 2 → Law V) (P C : ℝ)
    (μ : Law (Assignment 2 I V)) :=
  ∀ T a, P^(Paths.price (paths A) T) * μ.mass (pin T a) ≤
    C * (Paths.prior p).mass (pin T a)

/-- A cover only of the support. Overlaps are allowed, and there is no independence
assumption on the conditional distribution within a cell. -/
def Permit (A : Pattern 2 I E) (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop)
    (ι : Type) (C : ℝ) :=
  ∃ μ, permitPay A p (Paths.density p R) C μ ∧ ∃ H : ι → Assignment 2 I V → Prop,
    (∀ z, 0 < μ.p z → ∃ i, H i z) ∧ ∀ i, permitCross A R μ (H i)

theorem permit_atomic (v : Permit A p R ι C) : Atomic A p R C := by
  obtain ⟨μ,pay,H,all,cross⟩ := v
  refine ⟨μ,?_,pay⟩
  rw [← scan_parents]
  intro z hz
  obtain ⟨i,hi⟩ := all z hz
  exact cross i z z hz hi hz hi

theorem permit_independent (x y : Law (I → V))
    (valid : ∀ z, 0 < (joint x (fun _ => y)).p z → fits A R z)
    (pay : permitPay A p (Paths.density p R) C (joint x (fun _ => y))) :
    Permit A p R Unit C := by
  refine ⟨_,pay,fun _ _ => True,fun _ _ => ⟨(),trivial⟩,?_⟩
  intro _ z z' hz _ hz' _
  obtain ⟨⟨u,v⟩,w,rfl⟩ :=
    (draw x (fun _ => y)).preimage_pos (fun z => sides z.1 z.2) _ hz
  obtain ⟨⟨u',v'⟩,w',rfl⟩ :=
    (draw x (fun _ => y)).preimage_pos (fun z => sides z.1 z.2) _ hz'
  have c := (draw x (fun _ => y)).map_pos (fun z => sides z.1 z.2)
    (u,v') (draw_pos.mpr ⟨(draw_pos.mp w).1,(draw_pos.mp w').2⟩)
  rw [← scan_parents] at valid
  exact valid _ c

theorem permit_spread (v : Spread A p R C) : Permit A p R Unit C := by
  obtain ⟨F,G,_,_,valid,pay⟩ := v
  exact permit_independent _ _ valid pay

end FormalResearch.Discrete.Paths.Fan
