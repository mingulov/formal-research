import FormalResearch.Discrete.PathRows

/-!
# Partite patterns and their path costs

Coordinates are in reverse part order: 0 is the latest part, so
deletion is Fin.succ restriction. An edge index may repeat a tuple.
Use extra isolated slots to give every part the same slot type I.
Unused labels in a common domain V may be assigned probability zero.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {r : ℕ} {I E V X : Type}

abbrev Pattern (r : ℕ) (I E : Type) := Fin r → E → I
abbrev Assignment (r : ℕ) (I V : Type) := Fin r → I → V
abbrev Scope (r : ℕ) (I : Type) := Fin r → Finset I

def push (x : X) (y : Fin r → X) : Fin (r+1) → X :=
  Fin.cons (α := fun _ => X) x y

def earlier (y : Fin (r+1) → X) : Fin r → X := fun j => y j.succ

@[simp] theorem push_zero (x : X) (y : Fin r → X) : push x y 0 = x :=
  Fin.cons_zero ..

@[simp] theorem push_succ (x : X) (y : Fin r → X) (j : Fin r) :
    push x y j.succ = y j := Fin.cons_succ ..

theorem push_earlier (y : Fin (r+1) → X) : push (y 0) (earlier y) = y :=
  Fin.cons_self_tail y

def fits (A : Pattern r I E) (R : (Fin r → V) → Prop) (x : Assignment r I V) :=
  ∀ e, R (fun j => x j (A j e))

def link (R : (Fin (r+1) → V) → Prop) (z : V) (x : Fin r → V) := R (push z x)

def accepts (A : Pattern (r+1) I E) (R : (Fin (r+1) → V) → Prop) (v : I)
    (y : Assignment r I V) (z : V) :=
  ∀ e, A 0 e = v → link R z (fun j => y j (A j.succ e))

theorem fits_push (A : Pattern (r+1) I E) (R : (Fin (r+1) → V) → Prop)
    (x : I → V) (y : Assignment r I V)
    (h : ∀ v, accepts A R v y (x v)) : fits A R (push x y) := by
  intro e
  have a := h (A 0 e) e rfl
  unfold link at a
  refine Eq.mp (congrArg R ?_) a
  funext j
  cases j using Fin.cases <;> simp

def Local (S : Scope r I) (f : Assignment r I V → ℝ) :=
  ∀ x y, (∀ i, ∀ v ∈ S i, x i v = y i v) → f x = f y

def price (w : Assignment r I ℕ) (S : Scope r I) := ∑ i, ∑ v ∈ S i, w i v

theorem price_push (w : Assignment r I ℕ) (s : I → ℕ) (S : Scope (r+1) I) :
    price (push s w) S = (∑ v ∈ S 0, s v) + price w (earlier S) := by
  rw [price,Fin.sum_univ_succ]
  simp only [push_zero,push_succ,price,earlier]

variable [Fintype I]

def neighbors (A : Pattern (r+1) I E) (v : I) : Scope r I :=
  fun i => univ.filter (fun u => ∃ e, A 0 e = v ∧ A i.succ e = u)

def charge (A : Pattern (r+1) I E) (w : Assignment r I ℕ) (v : I) :=
  if ∃ e, A 0 e = v then max 1 (price w (neighbors A v)) else 0

def paths : {r : ℕ} → Pattern r I E → Assignment r I ℕ
  | 0, _ => fun j => Fin.elim0 j
  | _+1, A =>
    let w := paths (earlier A)
    push (charge A w) w

theorem paths_step (A : Pattern (r+1) I E) :
    paths A = push (charge A (paths (earlier A))) (paths (earlier A)) := by
  rw [paths]

theorem accepts_local (A : Pattern (r+1) I E) (R : (Fin (r+1) → V) → Prop)
    (v : I) (x y : Assignment r I V)
    (eq : ∀ i, ∀ u ∈ neighbors A v i, x i u = y i u) :
    accepts A R v x = accepts A R v y := by
  funext z
  have same (e : E) (he : A 0 e = v) :
      (fun j : Fin r => x j (A j.succ e)) = (fun j => y j (A j.succ e)) :=
    funext fun j => eq j _ (mem_filter.mpr ⟨mem_univ _,e,he,rfl⟩)
  exact propext ⟨fun h e he => (same e he) ▸ h e he,fun h e he => (same e he).symm ▸ h e he⟩

variable [DecidableEq I] [Fintype V]

def prior (p : Fin r → Law V) : Law (Assignment r I V) :=
  block (fun j => block (fun _ : I => p j))

def density (p : Fin r → Law V) (R : (Fin r → V) → Prop) := (block p).mass R

omit [Fintype I] [DecidableEq I] in
theorem block_push (p : Fin (r+1) → Law V) (f : (Fin (r+1) → V) → ℝ) :
    (block p).av f = (p 0).av (fun x => (block (earlier p)).av (fun y => f (push x y))) := by
  let e := Fin.consEquiv (n := r) (fun _ => V)
  rw [Law.av,← Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [Law.av,block,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change (∏ i, (p i).p (push x y i)) * f (push x y) = _
  rw [Fin.prod_univ_succ]
  simp only [push_zero,push_succ,earlier,mul_assoc]

omit [Fintype I] [DecidableEq I] in
theorem density_link (p : Fin (r+1) → Law V) (R : (Fin (r+1) → V) → Prop) :
    density p R = (p 0).av (fun z => density (earlier p) (link R z)) := by
  rw [density,Law.mass,block_push]
  rfl

theorem prior_push (p : Fin (r+1) → Law V) (f : Assignment (r+1) I V → ℝ) :
    (prior p).av f = (prior (earlier p)).av (fun y =>
      (block (fun _ : I => p 0)).av (fun x => f (push x y))) := by
  rw [Law.av_comm _ _ (fun y x => f (push x y))]
  exact block_push (fun j => block (fun _ : I => p j)) f

end FormalResearch.Discrete.Paths
