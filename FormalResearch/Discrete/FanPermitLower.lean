import FormalResearch.Discrete.FanPermitScale

/-!
# Exact independent lower bound for the thinned complement
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {q : Law Bool} {s x w z y t : ℝ}

theorem permit_block_charge (ha : 2 ≤ a) (h : permitTuned a q P)
    (nx : 1 ≤ x) (nz : 1 ≤ z) (ny : 1 ≤ y)
    (u : P ≤ x * (1-s)) (v : P ≤ z * (1-s)) (e : s = (k:ℝ)/(2*a))
    (b : P^a ≤ y * (q.p true * s)) :
    (2*P)^a ≤ (x^(a-1)*z)*y^(2*a) := by
  have c := permit_quadratic ha ny e (permit_tax_paid ha h b)
  have hp := (permit_tuned_interval ha h).1
  have m : 2*P ≤ x*y^2 := by
    linarith only [u,mul_le_mul_of_nonneg_left c (zero_le_one.trans nx)]
  have n : 2*P ≤ z*y^2 := by
    linarith only [v,mul_le_mul_of_nonneg_left c (zero_le_one.trans nz)]
  have g := mul_le_mul (pow_le_pow_left₀ (by positivity) m (a-1)) n
    (by positivity) (pow_nonneg (mul_nonneg (zero_le_one.trans nx) (sq_nonneg y)) _)
  have e₁ : a-1+1 = a := Nat.sub_add_cancel (by omega)
  rw [← pow_succ,e₁,mul_pow x (y^2)] at g
  refine g.trans_eq ?_
  rw [pow_mul,← (congrArg (fun n => (y^2)^n) e₁),pow_succ]
  ring

theorem permit_lower [NeZero (2*a)] (ha : 2 ≤ a) (h : permitTuned a q P)
    (v : permitFive (permitPriors (2*a) q) permitDifferent P a a (2*a) C) :
    permitCost a P ≤ C := by
  obtain ⟨Y,H,x,w,z,y,t,nx,nw,nz,ny,nt,cx,cw,cz,cy,ct,b⟩ := v
  obtain ⟨hp,_,_,n,_⟩ := permit_tuned_interval ha h
  obtain ⟨u,_⟩ := permit_ratio hp nx cx
  obtain ⟨g,l⟩ := permit_ratio hp nw cw
  have d := cz.trans (mul_le_mul_of_nonneg_left (Law.mass_le _ (fun _ h => h.1))
    (zero_le_one.trans nz))
  rw [permit_early _ u,Nat.cast_mul,Nat.cast_ofNat] at cx d
  rw [permit_early _ g,Nat.cast_mul,Nat.cast_ofNat] at cw
  rw [permit_later _ u,Nat.cast_mul,Nat.cast_ofNat] at cy
  rw [permit_later _ g,Nat.cast_mul,Nat.cast_ofNat] at ct
  rw [Nat.cast_mul,Nat.cast_ofNat] at l
  have m := permit_block_charge ha h nx nz ny cx d (k:=permitSize Y) rfl cy
  have t₀ := permit_hub_charge ha h ((div_lt_one (by positivity)).mpr l) nw nt cw ct
  have tax : 0 ≤ permitTax a := by
    unfold permitTax
    linarith only [show (2:ℝ) ≤ a by exact_mod_cast ha]
  unfold permitCost
  refine (mul_le_mul m t₀ (by positivity) ?_).trans (le_trans (by ring_nf; exact le_rfl) b)
  exact mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans nx) _) (zero_le_one.trans nz))
    (pow_nonneg (zero_le_one.trans ny) _)

end FormalResearch.Discrete.Paths.Fan
