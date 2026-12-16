import FormalResearch.Discrete.FanOverlapWindow

/-!
# A ternary sector and independent high-column permissions
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {m : ℕ} [NeZero m]

/-- Type 0 belongs to both sectors, type 1 to low only and type 2 to high only. -/
def clusterLetter (m : ℕ) [NeZero m] (r : Fin 3) (f : Letter m → Bool) : Badge m :=
  ((0,if r = 2 then ∅ else {0}),if r = 1 then false else true,f)

def clusterEarlier (m : ℕ) [NeZero m] (q : Law (Fin 3)) (u : Law Bool) :=
  (q.independent (iid (Letter m) u)).map (fun z => clusterLetter m z.1 z.2)

def clusterLow (x : Badge m) := 0 ∈ x.1.2

def clusterHigh (x : Badge m) := flagged x

def clusterRel (z : Fin 2 → Badge m) :=
  if flagged (z 0) then clusterHigh (z 1) ∧ (z 1).2.2 (z 0).1.1 = true
  else clusterLow (z 1)

theorem cluster_low (m : ℕ) [NeZero m] (q : Law (Fin 3)) (u : Law Bool) :
    (clusterEarlier m q u).mass clusterLow = q.mass (fun r => r ≠ 2) := by
  rw [clusterEarlier,Law.mass_map,Law.independent_mass]
  apply Law.av_congr
  intro r _
  by_cases g : r = 2 <;> simp [clusterLow,clusterLetter,g,Law.mass,Law.av_const]

theorem cluster_inter (m : ℕ) [NeZero m] (q : Law (Fin 3)) (u : Law Bool) :
    (clusterEarlier m q u).mass (fun x => clusterHigh x ∧ clusterLow x) = q.p 0 := by
  rw [clusterEarlier,Law.mass_map,Law.independent_mass,← Law.mass_single]
  apply Law.av_congr
  intro r _
  by_cases a : r = 2
  · simp [a,clusterLow,clusterLetter,Law.mass,Law.av_const]
  by_cases b : r = 1
  · simp [b,clusterHigh,flagged,clusterLetter,Law.mass,Law.av_const]
  have e : r = 0 := by omega
  simp [e,clusterLow,clusterHigh,flagged,clusterLetter,Law.mass,Law.av_const,
    show (0:Fin 3) ≠ 2 by decide]

theorem cluster_many (m : ℕ) [NeZero m] (q : Law (Fin 3)) (u : Law Bool)
    (s : Finset (Letter m)) :
    (clusterEarlier m q u).mass (fun x => clusterHigh x ∧ ∀ k ∈ s, x.2.2 k = true) =
      q.mass (fun r => r ≠ 1) * (u.p true)^s.card := by
  rw [clusterEarlier,Law.mass_map,Law.independent_mass]
  have a : (iid (Letter m) u).mass (fun f => ∀ k ∈ s, f k = true) = (u.p true)^s.card := by
    rw [iid,slice_mass u _ (fun _ => true),prod_const]
  conv_rhs => rw [mul_comm,Law.mass,← Law.av_scale]
  apply Law.av_congr
  intro r _
  by_cases g : r = 1
  · simp [g,clusterHigh,flagged,clusterLetter,Law.mass,Law.av_const]
  simpa only [clusterHigh,flagged,clusterLetter,g,↓reduceIte,true_and,if_pos g,mul_one] using a

theorem cluster_density (m : ℕ) [NeZero m] (q : Law (Fin 3)) (u v : Law Bool) :
    Paths.density (sides (clusterEarlier m q u) (marked m v)) clusterRel =
      v.p false * q.mass (fun r => r ≠ 2) + v.p true * (q.mass (fun r => r ≠ 1)*u.p true) := by
  rw [← column_mean]
  change (marked m v).av (fun y => (clusterEarlier m q u).mass
    (fun x => clusterRel (sides x y))) = _
  rw [marked,Law.av_map,Law.independent_av]
  conv_rhs => rw [← (printLaw m).av_const (_+_)]
  apply Law.av_congr
  intro x _
  have a : (clusterEarlier m q u).mass
      (fun z => clusterRel (sides z (x,true,fun _ => false))) =
      q.mass (fun r => r ≠ 1)*u.p true := by
    simpa [clusterRel,sides,flagged] using cluster_many m q u {x.1}
  have b : (clusterEarlier m q u).mass
      (fun z => clusterRel (sides z (x,false,fun _ => false))) =
      q.mass (fun r => r ≠ 2) := by
    simpa [clusterRel,sides,flagged] using cluster_low m q u
  rw [Law.av,Fintype.sum_bool,a,b,add_comm]

end FormalResearch.Discrete.Paths.Fan
