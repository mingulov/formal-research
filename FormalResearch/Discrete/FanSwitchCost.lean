import FormalResearch.Discrete.FanSwitchPath

/-!
# The endpoint price gap is independent of the cloning factor

Evaluate the gap at the small fixed relation before looking for
large individual or grouped changes.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


theorem clone_retention (w : Fin r → Law V) (f : Fin r → V → X)
    (G : (Fin r → X) → Prop) (h : 0 < Paths.density (fun j => (w j).map (f j)) G) :
    instanceRetention A w (fun z => G (act f z)) =
      instanceRetention A (fun j => (w j).map (f j)) G := by
  unfold instanceRetention
  congr 1
  ext x
  simp only [inverseOffers,Set.mem_ofPred,clone_iff w f G h]

theorem tariff_clones (p : Fin 2 → Law X) (f : Fin 2 → X → V) (R : (Fin 2 → V) → Prop)
    (h : 0 < Paths.density (fun j => (p j).map (f j)) R) :
    logTariff d p (fun z => R (act f z)) = logTariff d (fun j => (p j).map (f j)) R := by
  unfold logTariff starMass
  rw [clone_retention p f R h]

theorem flip_log_gap (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (h : UnitChange (starCopies 1 d) p P R R') :
    0 < logTariff d p R - logTariff d p R' := by
  obtain ⟨e,e',_,_,u,v⟩ := h
  rw [star_unit_price hd hp pl e] at v
  exact sub_pos.mpr (lt_of_le_of_lt ((star_unit_price hd hp pl e').mp u) (lt_of_not_ge v))
end FormalResearch.Discrete.Paths.Fan
