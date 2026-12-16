import FormalResearch.Discrete.FanFiniteFamily

/-!
# Every fixed factor fails throughout some punctured right neighbourhood
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {t x : ℝ}

theorem finite_near_escape (hd : 1 ≤ d) (ht : 1 < t) (nx : 1 < x)
    (g : 1 ≤ x^d*finiteBound d t) (C : ℝ) :
    ∀ᶠ P : ℝ in 𝓝[>] (1/(1+t)), 0 < P ∧ P < 1 ∧
      ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n → x^(m+1) ≤ (n:ℝ)+1 →
        ¬ FiniteAt (clusterPattern d m n) (3*finiteSize t (m+1)) P C := by
  have c := le_max_left (0:ℝ) C
  obtain ⟨δ,Q,_,k,q,l,v,o⟩ := finite_sector c ht
  have a : ∀ᶠ P : ℝ in 𝓝[>] (1/(1+t)), P ≤ Q :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds q)
  have r : ∀ᶠ P : ℝ in 𝓝[>] (1/(1+t)), 1/(1+t) < P := self_mem_nhdsWithin
  filter_upwards [a,r] with P pl p
  have hp := (by positivity : 0 < 1/(1+t)).trans p
  have hq := hp.trans_le pl
  have y : 0 < 1+t-δ := pos_of_mul_pos_left (by
    linarith only [o] : 0 < (1+t-δ)*Q) hq.le
  have b : P+t*P-1 ≤ δ*P := by linarith only [o,mul_le_mul_of_nonneg_left pl y.le]
  have w : max 0 C*(P+t*P-1) ≤ P/8 := by
    linarith only [mul_le_mul_of_nonneg_left b c,mul_le_mul_of_nonneg_right k hp.le]
  have u := (mul_le_mul_of_nonneg_left pl (zero_lt_one.trans ht).le).trans v
  refine ⟨hp,pl.trans_lt l,?_⟩
  filter_upwards [finite_escape hd ht nx g c p (pl.trans_lt l) u w] with m hm
  intro n s z f
  exact hm n s z (fun h p R e => enlarge (f h p R e) (le_max_right _ _))

theorem finite_below_critical (hd : 2 ≤ d) (ht : 1 < t)
    (nx : 1 < x) (z : x^d*finiteBound d t ≤ 1) :
    ∃ C : ℝ, ∀ P : ℝ, 0 < P → P ≤ 1/(1+t) → ∀ m,
      FiniteAt (clusterPattern d m (clusterWidth x m)) (3*finiteSize t (m+1)) P C := by
  have c : 1 ≤ 1+(x-1)⁻¹ := le_add_of_nonneg_right (inv_nonneg.mpr (sub_nonneg.mpr nx.le))
  refine ⟨finitePrice d t x (1+(x-1)⁻¹) (1/8),?_⟩
  intro P hp pl m V _ l p R e
  obtain ⟨len,i,j⟩ := cluster_sizes d m (clusterWidth x m)
  obtain ⟨s,_,a⟩ := cluster_width nx m
  have r := cluster_shape (by omega : 1 ≤ d) s
  have b : ((clusterW d m (clusterWidth x m)).card:ℝ) ≤
      (1+(x-1)⁻¹)*x^(clusterU d m (clusterWidth x m)).card := by
    rw [i,j]
    push_cast
    exact a
  rw [← i] at l
  have h := finite_upper r (by omega) ht.le nx c b (by norm_num : (0:ℝ) < 1/8)
    le_rfl hp (Or.inl (by rw [len]; exact finite_below ht.le nx hp pl z)) l p R e
  rwa [len] at h

end FormalResearch.Discrete.Paths.Fan
