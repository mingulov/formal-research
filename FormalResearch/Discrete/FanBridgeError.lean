import FormalResearch.Discrete.FanBridgeScalar

/-!
# Two estimates for the mass lost to clipping the singleton side
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {s : ℕ} {P m : ℝ}

def brushGeom (s : ℕ) (P : ℝ) := ∑ j ∈ range s, P^j
def brushError (s : ℕ) (P : ℝ) := P^(s-1)/(4*brushGeom s P)

theorem brush_geom_pos (h : 2 ≤ s) (n : 0 < P) : 0 < brushGeom s P :=
  sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr (by omega))

theorem brush_geom_eq (s : ℕ) (P : ℝ) : brushGeom s P * (1-P) = 1-P^s :=
  geom_sum_mul_neg P s

theorem brush_geom_left (h : 3 ≤ s) (hp : 0 < P) (l : P ≤ corner s) :
    P^(s-2) ≤ 2*retained s*(1-corner s)*brushGeom s P := by
  have b : 2 ≤ s := by omega
  obtain ⟨n,w,k⟩ := corner_spec b
  obtain ⟨a,_,g,_⟩ := brush_corner b
  have d : 0 < (s:ℝ) := by positivity
  have v : 1 ≤ 2*retained s*corner s*(s-1:ℝ) := by
    have u : (3:ℝ) ≤ s := by exact_mod_cast h
    have y := (retained_spec b).1
    have t := mul_le_mul_of_nonneg_left (show 2*(s:ℝ) ≤ 3*(s-1:ℝ) by linarith) y.le
    have z := mul_le_mul_of_nonneg_left a (show 0 ≤ retained s*(s-1:ℝ) from
      mul_nonneg y.le (by linarith))
    linarith only [g,t,z]
  let u := corner s
  have q : P^(s-2)*brushGeom (s-1) u ≤ u^(s-2)*brushGeom s P := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (show brushGeom (s-1) P ≤ brushGeom s P from
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega : s-1 ≤ s)) (fun _ _ _ => by positivity))
      (pow_nonneg n.le (s-2)))
    rw [brushGeom,brushGeom,mul_sum,mul_sum]
    apply sum_le_sum
    intro j hj
    have f : j ≤ s-2 := by have := mem_range.mp hj; omega
    have y := pow_le_pow_left₀ hp.le l (s-2-j)
    rw [← Nat.sub_add_cancel f,pow_add,pow_add]
    exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right y (pow_nonneg hp.le j)) (pow_nonneg n.le j)) (le_of_eq (by ring))
  have j : s*u*brushGeom (s-1) u*(1-u) = u*(s-1:ℝ) := by
    rw [mul_assoc,brush_geom_eq]
    change (s:ℝ)*corner s*(1-corner s^(s-1)) = _
    unfold u
    linarith only [congrArg (fun x : ℝ => x * corner s) k]
  have f : (s:ℝ)*u*u^(s-2) = 1 := by
    rw [mul_assoc,← pow_succ',show s-2+1=s-1 by omega]
    exact k
  have m := mul_le_mul_of_nonneg_left q (mul_nonneg (mul_pos d n).le (sub_pos.mpr w).le)
  have z : u*(s-1:ℝ)*P^(s-2) ≤ (1-u)*brushGeom s P := by
    linarith only [m,congrArg (fun x : ℝ => x * P^(s-2)) j,
      congrArg (fun x : ℝ => x * (1-u)*brushGeom s P) f]
  have v₀ := mul_le_mul_of_nonneg_right v (pow_nonneg hp.le (s-2))
  have z₀ := mul_le_mul_of_nonneg_left z (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (retained_spec b).1.le)
  unfold u at z₀
  linarith only [v₀,z₀]

theorem brush_geom_right (h : 4 ≤ s) (l : corner s ≤ P) (b : P^(s-1) ≤ retained s) :
    P^(s-2) ≤ 2*retained s*(1-corner s)*brushGeom s P := by
  have hs : 2 ≤ s := by omega
  obtain ⟨n,w,_⟩ := corner_spec hs
  have d : (4:ℝ) ≤ s := by exact_mod_cast h
  have v : 4*corner s^s ≤ corner s :=
    (mul_le_mul_of_nonneg_right d (pow_nonneg n.le s)).trans_eq (corner_mass hs)
  have a : 1/2 ≤ corner s*(1-corner s^s) := by
    have f := brush_corner_four h
    nlinarith only [mul_le_mul_of_nonneg_left v n.le,
      mul_nonneg (sub_nonneg.mpr f) (show 0 ≤ 4-5/8-corner s by linarith)]
  have g : brushGeom s (corner s) ≤ brushGeom s P :=
    sum_le_sum fun j _ => pow_le_pow_left₀ n.le l j
  have r := mul_le_mul_of_nonneg_right g (sub_pos.mpr w).le
  rw [brush_geom_eq] at r
  have z : 1/2 ≤ corner s*((1-corner s)*brushGeom s P) := by
    rw [mul_comm (1-corner s)]
    exact a.trans (mul_le_mul_of_nonneg_left r n.le)
  have f : corner s*P^(s-2) ≤ retained s := by
    refine (mul_le_mul_of_nonneg_right l (pow_nonneg (n.le.trans l) (s-2))).trans ?_
    rw [← pow_succ',show s-2+1=s-1 by omega]
    exact b
  apply le_of_mul_le_mul_left _ n
  linarith only [f,mul_le_mul_of_nonneg_left z (retained_spec hs).1.le]

theorem brush_error (h : 3 ≤ s) (hp : 0 < P) (b : P^(s-1) ≤ retained s) :
    brushError s P ≤ retained s*P*(1-corner s)/2 := by
  have k : 2 ≤ s := by omega
  have q : P^(s-2) ≤ 2*retained s*(1-corner s)*brushGeom s P := by
    rcases le_total P (corner s) with e|e
    · exact brush_geom_left h hp e
    rcases h.eq_or_lt with v|v
    · subst s
      obtain ⟨_,f,g,_⟩ := brush_corner k
      have t : 1/3 ≤ 2*retained 3*(1-corner 3) := by
        norm_num at f g
        nlinarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right t (brush_geom_pos k hp).le)
      norm_num [brushGeom,sum_range_succ]
      nlinarith [sq_nonneg (1-P)]
    exact brush_geom_right v e b
  rw [brushError,div_le_iff₀ (mul_pos (by norm_num) (brush_geom_pos k hp))]
  rw [show s-1=s-2+1 by omega,pow_succ]
  linarith only [mul_le_mul_of_nonneg_right q hp.le]

end FormalResearch.Discrete.Paths.Fan
