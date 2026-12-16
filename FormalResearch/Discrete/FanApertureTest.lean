import FormalResearch.Discrete.FanApertureSector

/-!
# A two-sector obstruction on exactly three times the matrix width
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m r : ℕ} [NeZero m] {f : FiniteTable m} {ε : ℝ}

theorem aperture_test (s : ClusterRows A U W J i j) (hp : 0 < P) (c : 1 ≤ C)
    (u : SpreadAt A (3*m) P C) (thin : apertureThin r f)
    (l : L ≤ 1) (v : h ≤ 1) (o : 1 ≤ L+h) (n : 0 ≤ β) (b : β ≤ 1)
    (e : (1-β)*L+β*(h*finiteMean m f) = P)
    (case' : β = 1 ∨ (C*(L/P)^(apertureWidth P Q U.card W.card) ≤ 1/4 ∧
      (P ≤ Q → C*(L+h-1) < P))) :
    (m:ℝ)*P^U.card ≤ C^2*β*r/P := by
  let q := overlapEarlier L h l v o
  let w := overlapLater β n b
  have a : q.mass (fun r => r ≠ 2) = L := by
    norm_num [q,Law.mass,Law.av,overlapEarlier,Fin.sum_univ_succ,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  have t : q.mass (fun r => r ≠ 1) = h := by
    norm_num [q,Law.mass,Law.av,overlapEarlier,Fin.sum_univ_succ,
      show (2:Fin 3) ≠ 1 by decide]
  have y : Paths.density (sides (finiteSplit m q) (finiteSplit m w)) (finiteRel f) = P := by
    rw [finite_degree,a,t]
    exact e
  have N : Fintype.card (FiniteLetter m) ≤ 3*m := by simp [FiniteLetter]
  obtain ⟨Y,H,g⟩ := aperture_demand s hp y (u N _ _ y)
  have high (z) (hz : 0 < (finiteSplit m w).p z) (k : Y z) : z.1 = 0 := by
    rcases case' with d|⟨d,b⟩
    · by_contra no
      simp [finiteSplit,Law.independent,w,overlapLater,no,d] at hz
    exact aperture_forced hp c a g d b z k
  exact aperture_charge (q:=q) (v:=w) (G:=fun x =>
    permitFibre (finiteRel f) Y x ∧ permitFibre (finiteRel f) H x)
    thin (fun x y h a => h.1 y a) high hp c g.shared g.repeated

theorem aperture_plain (s : ClusterRows A U W J i j) (hp : 0 < P) (c : 1 ≤ C)
    (u : SpreadAt A (3*m) P C) (thin : apertureThin r f) (w : P ≤ finiteMean m f) :
    (m:ℝ)*P^U.card ≤ C^2*r/P := by
  have n := hp.trans_le w
  have d : 1 ≤ 1+P/finiteMean m f := le_add_of_nonneg_right (by positivity)
  have g := aperture_test (Q:=P) s hp c u thin le_rfl ((div_le_one n).mpr w) d
    zero_le_one le_rfl (by rw [div_mul_cancel₀ _ n.ne']; ring) (Or.inl rfl)
  simpa using g

end FormalResearch.Discrete.Paths.Fan
