import FormalResearch.Discrete.FanCoarsen

/-!
# Subset witnesses at a prescribed earlier law

On the same ambient alphabet, collapse the earlier rows by an
arbitrary subset. Two later letters suffice, with no change to
the earlier law and no required positivity on its individual entries.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {S₀ : Finset V}

def subsetLaw (w : Law V) (S : Finset V) := w.mass (fun i => i ∈ S)
def flag (S : Finset V) (i : V) := decide (i ∈ S)

theorem flag_true (w : Law V) (S : Finset V) : (w.map (flag S)).p true = subsetLaw w S := by
  rw [← Law.mass_single,Law.mass_map]
  simp [flag,subsetLaw]

theorem bool_density (a : α₀.p true = universalShare P q) (b : β₀.p true = P*q)
    (e : universalShare P q+(1-universalShare P q)*(P*q) = P) :
    Paths.density (sides α₀ β₀) binary = P := by
  have t := α₀.total
  have u := β₀.total
  rw [Fintype.sum_bool,a] at t
  rw [Fintype.sum_bool,b] at u
  rw [side_density]
  simp [Fan.density,Law.av,Law.mass,relation,a,b]
  rw [show α₀.p false = 1-universalShare P q by linarith,
      show β₀.p false = 1-P*q by linarith]
  linarith

theorem two_letters [Nontrivial V] (a : 0 ≤ q) (b : q ≤ 1) :
    ∃ β : Law V, ∃ t : V, (β.map (flag {t})).p true = q ∧
      ∃ s : V, ∀ i, 0 < β.p i → i = t ∨ i = s := by
  obtain ⟨t,s,n⟩ := exists_pair_ne V
  let f (i : Bool) := if i then t else s
  refine ⟨(coin q a b).map f,t,?_,s,?_⟩
  · rw [flag_true,subsetLaw,Law.mass_map]
    have e : (fun i => f i ∈ ({t} : Finset V)) = (fun i => i = true) := by
      funext i; cases i <;> simp [f,n.symm]
    rw [e,Law.mass_single]
    rfl
  · intro i hi
    obtain ⟨x,_,rfl⟩ := Law.preimage_pos _ _ _ hi
    cases x <;> simp [f]

def subsetOR (S : Finset V) (t : V) (z : Fin 2 → V) :=
  z 1 ∈ S ∨ z 0 = t

theorem prescribed_witness [Nontrivial V] (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (k : subsetLaw w S₀ < P) :
    ∃ β : Law V, ∃ t s : V, (∀ i, 0 < β.p i → i = t ∨ i = s) ∧
      Paths.density (sides w β) (subsetOR S₀ t) = P ∧ ∀ C : ℝ,
      Atomic D (sides w β) (subsetOR S₀ t) C →
        (forestValue D P (remainingPoint P (subsetLaw w S₀)))⁻¹ ≤ C := by
  let q := remainingPoint P (subsetLaw w S₀)
  obtain ⟨hq,a,_⟩ := remaining_spec hp pl (show 0 ≤ subsetLaw w S₀ from Law.mass_nonneg _ _) k
  obtain ⟨β,t,b,s,n⟩ := two_letters (V:=V) (mul_nonneg hp.le hq.1)
    ((mul_le_of_le_one_right hp.le hq.2).trans pl.le)
  let f := sides (flag S₀) (flag {t})
  let p := sides w β
  let α := w.map (flag S₀)
  let γ := β.map (flag {t})
  have m : (fun j => (p j).map (f j)) = sides α γ := by funext j; fin_cases j <;> rfl
  have r : subsetOR S₀ t = (fun z => binary (act f z)) := by
    funext z
    simp [binary,act,relation,f,sides,flag,subsetOR]
  have v : α.p true = universalShare P q := (flag_true w S₀).trans a.symm
  have e := bool_density v b (share_spec hp pl hq.1 hq.2).2.2
  refine ⟨β,t,s,n,?_,?_⟩
  · rw [r,coarse_density,m]
    exact e
  intro C h
  rw [r] at h
  have u := coarse_atomic p f binary h
  rw [m] at u
  exact (forest_binary_iff g hp pl hq v b e).mp u
end FormalResearch.Discrete.Paths.Fan
