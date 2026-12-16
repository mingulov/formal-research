import FormalResearch.Discrete.PackedTraceAdjoint

/-!
# Obstruction at every nonsemiprimitive order
-/

noncomputable section
set_option synthInstance.maxSize 1024
namespace FormalResearch.Discrete.Tight.Packed
open FormalResearch.Discrete.Tight.Star
open Real Finset
open scoped Classical

variable {K : Type} [Field K] [CharP K 3] [Algebra Trice K] [Fintype K]
  {k s t b l d : ℕ} (β : K ≃ₗ[Trice] Signal k)

theorem trace_obstruction (e : 3*l=b+1) (v : b ∣ 3^k-1)
    (r : ∀ j : ℕ, ¬b ∣ 3^j+1) (f : K → Signal t)
    (p : ∀ i, Grade 2 (fun x => f x i) ∨ (Even b ∧ Grade 3 (fun x => f x i))) :
    ¬SideSafe β l f := by
  have c := orbit_field_size β
  have k' : 0<k := by
    by_contra! t
    rw [show k=0 by omega,pow_zero] at c
    exact (Fintype.one_lt_card (α:=K)).ne c.symm
  obtain ⟨u,a⟩ := orbit_root (K:=K) (b:=b) (by rw [c];exact v)
  intro h
  apply packet_bad β a e f h (z:=1) one_ne_zero
  intro i
  have q : Grade 2 (packet u b (fun x => f x i)) := by
    rcases p i with y|⟨n,y⟩
    · exact packet_grade y _ _
    exact packet_cubic y a (by omega) n
  exact polar_vanish q (packet_zero e _ _) (packet_step a _) (by rw [← c]; exact FiniteField.pow_card _) a k' r _

theorem trace_multiple (v : b ∣ 3^d-1) (j : ℕ) : b ∣ 3^(d*j)-1 := by
  have w : 1 ≡ 3^d [MOD b] := (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 3^d)).mpr v
  have t := (w.pow j).dvd'
  rwa [one_pow,← pow_mul] at t

theorem trace_odd_period (a : 2<b) (v : b ∣ 3^d-1) (h : Odd d) (j : ℕ) :
    ¬b ∣ 3^j+1 := by
  intro e
  have y := e.trans (Odd.nat_add_dvd_pow_add_pow (3^j) 1 h)
  rw [one_pow,← pow_mul,mul_comm j d] at y
  have z := Nat.dvd_sub y (trace_multiple v j)
  have p : 0<(3:ℕ)^(d*j) := by positivity
  rw [show 3^(d*j)+1-(3^(d*j)-1)=2 by omega] at z
  exact a.not_ge (Nat.le_of_dvd (by decide) z)

theorem trace_four (v : 5 ∣ k) (f : K → Signal t)
    (p : ∀ i, Grade 2 (fun x => f x i)) : ¬SideSafe β 4 f := by
  have w : 11 ∣ 3^5-1 := by decide
  exact trace_obstruction β (b:=11) (by decide) (by obtain ⟨j,rfl⟩ := v;exact trace_multiple w j)
    (trace_odd_period (by decide) w (by decide)) f (fun i => Or.inl (p i))

theorem trace_eight (v : 11 ∣ k) (f : K → Signal t)
    (p : ∀ i, Grade 2 (fun x => f x i)) : ¬SideSafe β 8 f := by
  have w : 23 ∣ 3^11-1 := by decide
  exact trace_obstruction β (b:=23) (by decide) (by obtain ⟨j,rfl⟩ := v;exact trace_multiple w j)
    (trace_odd_period (by decide) w (by decide)) f (fun i => Or.inl (p i))

end FormalResearch.Discrete.Tight.Packed
