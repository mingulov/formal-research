import FormalResearch.Discrete.FanBandPair

/-!
# A singleton anywhere in a connected component forces the star loss
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U : Finset I} {i a b : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P C : ℝ} {s : ℕ}

/-- Connect earlier sites through a chain of common later neighbours. -/
def bridgeReach (A : Pattern 2 I E) :=
  Relation.ReflTransGen (fun x y => ∃ j, x ∈ parents A j ∧ y ∈ parents A j)

omit [DecidableEq I] in
theorem bridge_same (z : Assignment 2 I Bool) (h : fits A same z)
    {x y : I} (r : bridgeReach A x y) : z 1 x = z 1 y := by
  induction r with
  | refl => rfl
  | tail _ t ih =>
    obtain ⟨j,u,v⟩ := t
    obtain ⟨e,w,q⟩ := mem_row.mp u
    obtain ⟨f,g,b⟩ := mem_row.mp v
    have m : z 1 (A 1 e) = z 0 (A 0 e) := h e
    have n : z 1 (A 1 f) = z 0 (A 0 f) := h f
    rw [q,w] at m
    rw [b,g] at n
    exact ih.trans (m.trans n.symm)

theorem bridge_cover (r : parents A a = {i}) (l : ∀ x ∈ U, bridgeReach A i x)
    {α β : Law Bool} (hp : 0 < P) (e : Paths.density (sides α β) same = P)
    (h : Atomic A (sides α β) same C) :
    1 ≤ C * (β.p false/P + (α.p true/P)^U.card) := by
  obtain ⟨μ,u,f⟩ := h
  let L : Scope 2 I := sides ∅ {a}
  let G : Scope 2 I := sides U ∅
  have m : 1 ≤ μ.mass (pin L (fun _ _ => false)) + μ.mass (pin G (fun _ _ => true)) := by
    apply fit_cover
    intro z hz
    have v := u z hz
    obtain ⟨w,t,q⟩ := mem_row.mp (show i ∈ parents A a by simp [r])
    have c : z 1 (A 1 w) = z 0 (A 0 w) := v w
    rw [q,t] at c
    cases g : z 1 i
    · left
      intro j x hx
      fin_cases j
      · rw [mem_singleton.mp (show x ∈ ({a} : Finset I) from hx)]
        exact c.symm.trans g
      exact (notMem_empty _ hx).elim
    right
    intro j x hx
    fin_cases j
    · exact (notMem_empty _ hx).elim
    exact (bridge_same z v (l x hx)).symm.trans g
  have j : Paths.price (paths A) L = 1 := by
    simp [Paths.price,Fin.sum_univ_two,L,sides,later_price,r]
  have k : Paths.price (paths A) G ≤ U.card := by
    simpa [G] using band_pin_price (A:=A) (W:=0) (J:=∅) (by simp) U
  have q := f L (fun _ _ => false)
  rw [e,j,pow_one] at q
  have g := f G (fun _ _ => true)
  rw [e] at g
  have t : P^U.card * μ.mass (pin G (fun _ _ => true)) ≤ _ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp.le
      (show P ≤ 1 from e ▸ Law.mass_one (block (sides α β)) same) k) (μ.mass_nonneg _)).trans g
  rw [mul_add]
  refine m.trans (add_le_add ?_ ?_)
  · rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
    simpa [L,pin_mass,Fin.prod_univ_two,sides] using q
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),mul_comm]
  simpa [G,marked_mass] using t

theorem bridge_test (r : parents A a = {i}) (l : ∀ x ∈ U, bridgeReach A i x)
    (h : Universal A C) {u : ℝ} (n : 0 < u) (v : u < 1)
    (hp : 0 < P) (t : P < 1/4) :
    1 ≤ C * ((1-u)/(1-2*u*P) + u^U.card) := by
  have z := mul_lt_of_lt_one_left hp v
  have d : 0 < 1-2*u*P := by linarith
  let q := P*(1-u)/(1-2*u*P)
  have qn : 0 ≤ q := div_nonneg (by nlinarith) d.le
  have qe : q ≤ 1 := (div_le_iff₀ d).mpr (by nlinarith)
  let α := coin (u*P) (by positivity) (by linarith)
  let β := coin (1-q) (by linarith) (by linarith)
  have eq : Paths.density (sides α β) same = P := by
    have a : q*(1-2*u*P)=P*(1-u) := div_mul_cancel₀ _ d.ne'
    rw [← column_mean]
    simp [α,β,sides,column,Law.av,Law.mass,coin,same]
    linarith only [a]
  have m := bridge_cover r l hp eq (h _ _ (by rwa [eq]))
  have b : β.p false = q := by simp [β,coin]
  rw [b,show α.p true=u*P from rfl,mul_div_cancel_right₀ _ hp.ne',
    show q/P=(1-u)/(1-2*u*P) by unfold q; field_simp] at m
  exact m

theorem bridge_lower (r : parents A a = {i}) (l : ∀ x ∈ U, bridgeReach A i x)
    (s : 2 ≤ U.card) (h : Universal A C) : loss U.card ≤ C := by
  obtain ⟨n,v,_⟩ := corner_spec s
  let u := corner U.card
  have id₀ : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have d : Tendsto (fun x : ℝ => 1-2*u*x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=2*u)).mul id₀)
  have g : Tendsto (fun x : ℝ => C*((1-u)/(1-2*u*x)+u^U.card))
      (𝓝[>] 0) (𝓝 (C*retained U.card)) := by
    simpa only [retained,Pi.div_apply,u,div_one] using (tendsto_const_nhds (x:=C)).mul
      (((tendsto_const_nhds (x:=1-u)).div d one_ne_zero).add (tendsto_const_nhds (x:=u^U.card)))
  rw [loss,inv_le_iff_one_le_mul₀ (retained_spec s).1]
  apply ge_of_tendsto g
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with x hx t
  exact bridge_test r l h n v hx t

end FormalResearch.Discrete.Paths.Fan
