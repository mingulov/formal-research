import FormalResearch.Discrete.FanErase

/-!
# Comparing the average and low-atom responses

At mean L, average replacement gain beats every low atom's
per-unit replacement rate as soon as twice the gain exceeds L.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


theorem response_expect (w : Law V) (G : (I → V) → ℝ) :
    w.av (coordinateResponse w G) = ∑ _ : I, (iid I w).av G := by
  unfold coordinateResponse
  rw [av_sum w univ (fun v i =>
    (iid I w).av (fun x => G (Function.update x i v)))]
  apply sum_congr rfl
  intro i _
  rw [Law.av,slot_exchange]
  apply sum_congr rfl
  intro x _
  rw [prod_erase_mul _ _ (mem_univ i)]
  rfl

theorem deletion_expect (n : ∀ i, 0 ≤ f i) (h : 0 ≤ L)
    (e : s*w.av f = L) {o : V} (z : f o = 0) :
    let G := reliefAt (I:=Fin s) L f
    let T := coordinateResponse w G
    let v := iid (Fin s) w
    2*v.av G - L + v.av (usedAt L f) ≤ w.av T - T o := by
  intro G T v
  have a (x : Fin s → V) :
      2*G x - (∑ i, f (x i)) + usedAt L f x ≤
        ∑ i, (G x - G (Function.update x i o)) := by
    simp only [G,reliefAt,usedAt,reset_sum,z,add_zero]
    exact relief_delete _ (fun i => n _) h
  have t := v.av_le a
  rw [Law.av_add,Law.av_sub,Law.av_scale,av_sum v univ
    (fun x i => G x - G (Function.update x i o))] at t
  unfold v T at *
  simp only [iid_av_total,card_univ,Fintype.card_fin,e,Law.av_sub,sum_sub_distrib] at t
  rw [response_expect]
  exact t

theorem low_expect (n : ∀ i, 0 ≤ f i) (h : 0 < L)
    {o : V} (z : f o = 0) {j : V} (l : f j ≤ L) (s : ℕ) (w : Law V) :
    let G := reliefAt (I:=Fin s) L f
    let T := coordinateResponse w G
    L*(T j-T o) ≤ (s:ℝ)*(iid (Fin s) w).av (usedAt L f)*f j := by
  intro G T
  have a (x : Fin s → V) (i : Fin s) :
      L*(G (Function.update x i j)-G (Function.update x i o)) ≤ f j*usedAt L f x := by
    let S := ∑ k, f (x k)
    have u : 0 ≤ S-f (x i) := sub_nonneg.mpr (single_le_sum (f:=fun i => f (x i))
      (fun k _ => n _) (mem_univ i))
    simp only [G,reliefAt,reset_sum,z,add_zero]
    exact (jump_low h u (n j) l).trans (mul_le_mul_of_nonneg_left
      (min_le_min (sub_le_self S (n _)) le_rfl) (n _))
  let v := iid (Fin s) w
  have b (i : Fin s) := v.av_le (fun x => a x i)
  simp only [Law.av_scale,Law.av_sub] at b
  have c := sum_le_sum (s:=univ) (fun i _ => b i)
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at c
  rw [mul_assoc (s:ℝ),mul_comm _ (f j)]
  exact c

end FormalResearch.Discrete.Paths.Fan
