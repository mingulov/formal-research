import FormalResearch.Discrete.FanConeHole

/-!
# Attainment with a bounded degree multiplier

Unbounded degrees are allowed. A cutoff depending on a single
nontrivial witness reduces the maximum to a finite comparison.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k D K h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop}
variable {P A B W q u m n a b x y : ℝ}

def coneResponses (V : Type) [Fintype V] [Nonempty V] (d k : ℕ) : Set ℝ :=
  {z | ∃ (R : (Fin 2 → V) → Prop) (D K : ℕ), 2 ≤ D ∧ D < K ∧ d*K ≤ k*D ∧
    0 < Paths.density (uniformPair V) R ∧ Paths.density (uniformPair V) R < 1 ∧
    starContrast (uniformPair V) R D K = z}

def conePeak (V : Type) [Fintype V] [Nonempty V] (d k : ℕ) := sSup (coneResponses V d k)

theorem cone_truncate (V : Type) [Fintype V] [Nonempty V] (hd : 0 < d)
    (k : ℕ) (g : 1 < x) :
    {z ∈ coneResponses V d k | x ≤ z}.Finite := by
  have n : 1 ≤ (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.card_pos (α:=V))
  obtain ⟨N,t⟩ := eventually_atTop.mp ((tendsto_order.mp (width_limit n)).2 x g)
  let f : ((Fin 2 → V) → Prop) × Fin N × Fin (k*N+1) → ℝ :=
    fun a => starContrast (uniformPair V) a.1 a.2.1 a.2.2
  apply (Set.finite_range f).subset
  rintro z ⟨⟨R,D,K,e,u,r,p,l,rfl⟩,b⟩
  have a : D < N := by
    by_contra! h
    exact (t D h).not_ge (b.trans (width_upper e (e.trans u.le) p l rfl))
  have c := (Nat.le_mul_of_pos_left K hd).trans (r.trans (Nat.mul_le_mul_left k a.le))
  exact ⟨(R,⟨D,a⟩,⟨K,Nat.lt_succ_iff.mpr c⟩),rfl⟩

theorem cone_witness [Nontrivial V] (v : V) (hd : 2 ≤ d) (hk : d < k) :
    ∃ z ∈ coneResponses V d k, max 1 (coneModel (Fintype.card V-1) d k) ≤ z := by
  have h : 1 < (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=V))
  obtain ⟨D,K,e,u,r,g⟩ := cone_hole v hd hk
  obtain ⟨p,t,l,_⟩ := width_pp h
  have y := hole_density v h
  exact ⟨_,⟨oneHole v,D,K,e,u,r,(p.trans t).trans_eq y.symm,y.trans_lt l,rfl⟩,g⟩

theorem cone_attained (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d) (hk : d < k) :
    IsGreatest (coneResponses V d k) (conePeak V d k) := by
  suffices ∃ z, IsGreatest (coneResponses V d k) z by
    obtain ⟨z,g⟩ := this
    rwa [conePeak,g.csSup_eq]
  by_cases a : ∃ x ∈ coneResponses V d k, 1 < x
  · obtain ⟨x,h,g⟩ := a
    have t := cone_truncate V (by omega : 0 < d) k g
    have v : x ∈ t.toFinset := t.mem_toFinset.mpr ⟨h,le_rfl⟩
    obtain ⟨z,j,f⟩ := Finset.exists_max_image _ (fun y => y) ⟨x,v⟩
    refine ⟨z,(t.mem_toFinset.mp j).1,?_⟩
    intro y w
    rcases le_total y x with l|l
    · exact l.trans (f x v)
    exact f y (t.mem_toFinset.mpr ⟨w,l⟩)
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨x,h,g⟩ := cone_witness v hd hk
  refine ⟨x,h,?_⟩
  intro y w
  exact (le_of_not_gt fun t => a ⟨y,w,t⟩).trans ((le_max_left _ _).trans g)

end FormalResearch.Discrete.Paths.Fan
