import FormalResearch.Discrete.FanPermitLower

/-!
# The balanced repeated support and a two-letter hub attain the bound
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {q : Law Bool}

theorem permit_upper [NeZero (2*a)] (ha : 3 ≤ a) (h : permitTuned a q P) :
    permitFive (permitPriors (2*a) q) permitDifferent P a a (2*a) (permitCost a P) := by
  have ha' : 2 ≤ a := by omega
  obtain ⟨hp,hq,r,n,m⟩ := permit_tuned_interval ha' h
  have ap : (0:ℝ) < a := by positivity
  let Y := permitPrefix (2*a) a
  let H := permitPrefix (2*a) 2
  have u : ¬Y none := by simp [Y,permitPrefix]
  have v : ¬H none := by simp [H,permitPrefix]
  have sub : ∀ x, H x → Y x := by
    rintro x ⟨t,eq,b⟩
    exact ⟨t,eq,b.trans_le ha'⟩
  have g : (permitSize Y:ℝ)/((2*a:ℕ):ℝ) = 1/2 := by
    rw [show permitSize Y = a from permit_prefix (by omega),Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have f : (permitSize H:ℝ)/((2*a:ℕ):ℝ) = 1/a := by
    rw [show permitSize H = 2 from permit_prefix (by omega),Nat.cast_mul,Nat.cast_ofNat]
    field_simp
  have ax : 1 ≤ 2*P := by linarith only [h.1]
  have aw : 1 ≤ P/(1-1/(a:ℝ)) := (one_le_div n).mpr m
  have at' : 1 ≤ permitTax a := by
    unfold permitTax
    linarith only [show (3:ℝ) ≤ a by exact_mod_cast ha]
  refine ⟨Y,H,2*P,P/(1-1/(a:ℝ)),2*P,1,permitTax a,ax,aw,ax,le_rfl,at',?_,?_,?_,?_,?_,?_⟩
  · rw [permit_early q u,g]; linarith
  · rw [permit_early q v,f,div_mul_cancel₀ _ n.ne']
  · rw [permit_subset sub,permit_early q u,g]; linarith
  · rw [permit_later q u,g,h.2.2]; linarith only [r]
  · rw [permit_later q v,f,h.2.2,h.2.1,permitTax]
    exact le_of_eq (by field_simp; ring)
  · rw [one_pow,one_mul,permitCost]
    have e : (2*P)^a = (2*P)^(a-1)*(2*P) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [e]
    exact le_of_eq (by ring)

theorem permit_atomic_unit [NeZero (2*a)] (ha : 2 ≤ a) (h : permitTuned a q P)
    (width : ∀ k, parents A k = ∅ ∨ (parents A k).card = a) :
    Atomic A (permitPriors (2*a) q) permitDifferent 1 := by
  obtain ⟨hp,_,r,_⟩ := permit_tuned_interval ha h
  have ap : (0:ℝ) < a := by positivity
  refine permit_unit hp (permit_tuned_density h) ?_
  intro k x
  rcases width k with e|e
  · rw [e,card_empty,pow_zero,volume,vacant]
  refine le_trans ?_ (permit_floor _ _ _)
  rw [e,Nat.cast_mul,Nat.cast_ofNat,show (a:ℝ)/(2*a) = 1/2 by field_simp,h.2.2]
  linarith only [r]

end FormalResearch.Discrete.Paths.Fan
