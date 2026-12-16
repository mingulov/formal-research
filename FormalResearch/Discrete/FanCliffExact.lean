import FormalResearch.Discrete.FanCliffTilt

/-!
# Both optimal exponents and both breakpoints together
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t τ σ ρ ε s x y z c : ℝ} {o : Bool}
variable {bs ds : ℕ → ℕ} {X Y : ℕ → ℝ}

/-- Closed-form phase diagram. Writing c = 1/log x (x > 1),
the saturation threshold is the same algebraic number for every
sequence and both optimization problems. -/
theorem cliff_exact (v : 2 ≤ a) :
    ∃ y : ℝ, 1 < y ∧ y < 2 ∧ y^a=cliffBase a y ∧
      ∀ x : ℝ, 1 < x →
        (cliffExponent a (1/log x)=1 ↔ 2 ≤ x) ∧
        (cliffExponent a (1/log x)=a ↔ x ≤ y) ∧
        (y < x → x < 2 →
          1 < log (cliffBase a x)/log x ∧ log (cliffBase a x)/log x < a ∧
            cliffExponent a (1/log x)=log (cliffBase a x)/log x) ∧
        ∀ (bs ds : ℕ → ℕ) (o : Bool), Tendsto bs atTop atTop →
          Tendsto (fun i => (ds i:ℝ)/log (bs i)) atTop (𝓝 (1/log x)) →
          Tendsto (fun i => log (cliffValue a (bs i) (ds i) o)/log (bs i))
            atTop (𝓝 (cliffExponent a (1/log x))) := by
  obtain ⟨y,⟨n,k,e⟩,_⟩ := cliff_root v
  refine ⟨y,n,k,e,fun x p => ⟨cliff_one_iff v p,cliff_saturation v p n e,
    cliff_strict v p n e,?_⟩⟩
  exact fun _ _ o l => cliff_exponent l v o (one_div_pos.mpr (log_pos p))

end FormalResearch.Discrete.Paths.Fan
