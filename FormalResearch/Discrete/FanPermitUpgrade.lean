import FormalResearch.Discrete.FanPermitFees

/-!
# A finite support cover buys an independent sampler
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {ι : Type} [Fintype ι]

theorem permit_upgrade (hp : 0 < Paths.density p R) (v : Permit A p R ι C) :
    Spread A p R ((Fintype.card ι : ℝ) * C) := by
  have nn := zero_le_one.trans (cap_ge_one (permit_atomic v))
  obtain ⟨μ,pay,H,all,cross⟩ := v
  obtain ⟨t,n,h⟩ := permit_heavy μ H all
  obtain ⟨f,nf,b,u⟩ := permit_fees hp pay n
  refine spread_enlarge (spread_product hp rfl (nf 1) (nf 0) (b 1) (b 0) ?_) ?_
  · rintro k l g _ _ _ _ ⟨z,hz,a,rfl⟩ ⟨z',hz',a',rfl⟩
    exact cross t z z' hz a hz' a' k l g
  apply le_of_mul_le_mul_right _ n
  exact u.trans (by nlinarith [mul_le_mul_of_nonneg_right h nn])

/-- The class of products of restrictions already attains every factor
achieved by a sampler with independent sides, even when there is
arbitrary dependence among coordinates on each side. -/
theorem permit_one_iff (hp : 0 < Paths.density p R) :
    Permit A p R Unit C ↔ Spread A p R C := by
  exact ⟨fun v => by simpa using permit_upgrade hp v,permit_spread⟩

omit [Fintype ι] in
theorem permit_token (s : Atomic A p R C) (f : Assignment 2 I V → ι)
    (ok : ∀ z z', fits A R z → fits A R z' → f z = f z' →
      ∀ k l, k ∈ parents A l → R (sides (z 1 k) (z' 0 l))) :
    Permit A p R ι C := by
  obtain ⟨μ,u,pay⟩ := s
  exact ⟨μ,pay,fun t z => f z = t,fun z _ => ⟨_,rfl⟩,
    fun _ z z' hz a hz' b => ok z z' (u z hz) (u z' hz') (a.trans b.symm)⟩

end FormalResearch.Discrete.Paths.Fan
