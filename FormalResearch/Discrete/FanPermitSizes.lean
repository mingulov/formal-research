import FormalResearch.Discrete.FanPermitOptimal

/-!
# Off-diagonal supports and their exact masses
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m] {q : Law Bool} {Y H : PermitV m → Prop}

def permitSize (Y : PermitV m → Prop) := (univ.filter (fun k : Fin m => Y (some k))).card

theorem permit_early (q : Law Bool) (e : ¬Y none) :
    (permitPriors m q 1).mass (permitFibre permitDifferent Y) =
      1-(permitSize Y:ℝ)/m := by
  change ((uniform (Fin m)).map some).mass _ = _
  rw [Law.mass_map]
  let B := univ.filter (fun k : Fin m => Y (some k))
  have t : (fun k => permitFibre permitDifferent Y (some k)) = (fun k => ¬k ∈ B) := by
    funext k
    simp only [B,mem_filter,mem_univ,true_and]
    apply propext
    constructor
    · exact fun h a => (h _ a).2 rfl
    · intro n x g
      exact ⟨fun v => e (v ▸ g),fun v => n ((show x = some k from v.symm) ▸ g)⟩
  rw [t,mass_compl,finite_uniform]
  rfl

theorem permit_later (q : Law Bool) (e : ¬Y none) :
    (permitPriors m q 0).mass Y = q.p true * ((permitSize Y:ℝ)/m) := by
  rw [permit_late _ _ e]
  let B := univ.filter (fun k : Fin m => Y (some k))
  have t : (fun k => Y (some k)) = (fun k => k ∈ B) := by funext k; simp [B]
  rw [t,finite_uniform]
  rfl

theorem permit_ratio (n : 0 < P) (a : 1 ≤ α)
    (g : P ≤ α * (permitPriors m q 1).mass (permitFibre permitDifferent Y)) :
    ¬Y none ∧ (permitSize Y : ℝ) < m := by
  have u := pos_of_mul_pos_right (n.trans_le g) (zero_le_one.trans a)
  have e : ¬Y none := by
    intro l
    have z : (permitPriors m q 1).mass (permitFibre permitDifferent Y) = 0 :=
      Law.mass_empty _ fun x h => (h _ l).1 rfl
    exact u.ne' z
  rw [permit_early q e] at u
  exact ⟨e,(div_lt_one (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m) : (0:ℝ) < m)).mp (sub_pos.mp u)⟩

omit [NeZero m] in
theorem permit_subset (v : ∀ x, H x → Y x) :
    (fun u => permitFibre permitDifferent Y u ∧ permitFibre permitDifferent H u) =
      permitFibre permitDifferent Y := by
  funext u
  exact propext ⟨And.left,fun a => ⟨a,fun w b => a w (v w b)⟩⟩

def permitPrefix (m k : ℕ) (y : PermitV m) := ∃ t : Fin m, y = some t ∧ t.val < k

omit [NeZero m] in
theorem permit_prefix (v : k ≤ m) : permitSize (permitPrefix m k) = k := by
  have t : univ.filter (fun x : Fin m => permitPrefix m k (some x)) =
      univ.image (Fin.castLE v) := by
    ext x
    simp only [mem_filter,mem_image,mem_univ,true_and,permitPrefix,Option.some.injEq]
    constructor
    · rintro ⟨z,rfl,hz⟩
      exact ⟨⟨x,hz⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,rfl,z.isLt⟩
  rw [permitSize,t,card_image_of_injective _ (Fin.castLE_injective v),card_univ,Fintype.card_fin]

end FormalResearch.Discrete.Paths.Fan
