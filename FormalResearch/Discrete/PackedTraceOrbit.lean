import FormalResearch.Discrete.PackedTwiceExcess

/-!
# Orbit sums for arbitrary side checks
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K]
  {k s t b l j : ℕ} (β : K ≃ₗ[Trice] Signal k) {u : Kˣ}

/-- The old prefix followed by arbitrary ternary functions. -/
def SideSafe (l : ℕ) (f : K → Signal t) :=
  ∀ x : Fin (3*l) → K, ∑ i, Fin.append (curve β l (x i)) (f (x i)) = 0 →
    ¬Function.Injective x

def packet (u : Kˣ) (b : ℕ) (f : K → Trice) (z : K) :=
  ∑ i, f (orbitList u z b i)

omit [CharP K 3] [Algebra Trice K] in
theorem packet_step (a : orderOf u=b) (f : K → Trice) (z : K) :
    packet u b f ((u:K)*z)=packet u b f z := by
  let G := fun n : ℕ => f (z*(u:K)^n)
  have h : ∑ i ∈ range b, G (i+1)=∑ i ∈ range b, G i := by
    have v := sum_range_succ' G b
    rw [sum_range_succ,show G b=G 0 by simp [G,orbit_unity a]] at v
    exact add_right_cancel v.symm
  simp only [packet,Fin.sum_univ_succ,orbitList,Fin.cons_zero,Fin.cons_succ]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => f ((u:K)*z*(u:K)^i)),
    Fin.sum_univ_eq_sum_range (fun i => f (z*(u:K)^i)),← h]
  exact sum_congr rfl fun i _ => by unfold G;rw [pow_succ];congr 1;ring

omit [CharP K 3] [Algebra Trice K] in
theorem packet_powers (a : orderOf u=b) (f : K → Trice) (z : K) (j : ℕ) :
    packet u b f ((u:K)^j*z)=packet u b f z := by
  induction j with
  | zero => rw [pow_zero,one_mul]
  | succ j h => rw [pow_succ',mul_assoc,packet_step a,h]

omit [CharP K 3] [Algebra Trice K] in
theorem packet_even (a : orderOf u=b) (p : 1 ≤ b) (q : Even b)
    (f : K → Trice) (z : K) : packet u b f (-z)=packet u b f z := by
  obtain ⟨d,rfl⟩ := q
  have t : ((u:K)^d)^2=1 := by rw [← pow_mul,mul_two,orbit_unity a]
  have r : (u:K)^d ≠ 1 := by
    intro v
    have c : u^d=1 := Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using v)
    have l := Nat.le_of_dvd (by omega : 0<d) (orderOf_dvd_iff_pow_eq_one.mpr c)
    omega
  have s := (sq_eq_one_iff.mp t).resolve_left r
  simpa only [s,neg_one_mul] using packet_powers a f z d

omit [CharP K 3] [Algebra Trice K] in
theorem packet_zero (e : 3*l=b+1) (u : Kˣ) (f : K → Trice) : packet u b f 0=0 := by
  have r : ∀ i, orbitList u 0 b i=0 := by
    intro i
    refine Fin.cases ?_ ?_ i <;> simp [orbitList]
  simp only [packet,r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← e,
    Nat.cast_mul,Nat.cast_ofNat,show (3:Trice)=0 by decide,zero_mul]

theorem packet_bad (a : orderOf u=b) (e : 3*l=b+1)
    (f : K → Signal t) (h : SideSafe β l f) {z : K} (p : z ≠ 0)
    (r : ∀ i, packet u b (fun x => f x i) z=0) : False := by
  unfold SideSafe at h
  rw [e] at h
  refine h (orbitList u z b) ?_ (orbit_injective a e p)
  funext j
  refine Fin.addCases ?_ ?_ j
  · intro w
    let y := grid k (2*l-1) w
    have g := orbit_moments (z:=z) a e (powerIndex y.1.val)
      (by rw [Fintype.card_fin]; unfold powerIndex; omega)
    have c := congrFun ((map_sum β _ _).symm.trans ((congrArg β g).trans β.map_zero)) y.2
    simpa only [Finset.sum_apply,Fin.append_left,curve,Pi.zero_apply] using c
  intro w
  simpa only [Finset.sum_apply,Fin.append_right,Pi.zero_apply,packet] using r w

end FormalResearch.Discrete.Tight.Packed
