import FormalResearch.Discrete.TourSix

/-!
# Sharp directed family

On Z/(2r), r≥3, the least forward displacement other than one
is a metric: adding two admissible nonnegative representatives
gives another one. LP and integral values are exactly 4r+2 and 6r.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]

variable {r : ℕ} [NeZero (2*r)]

abbrev RingN (r : ℕ) := ZMod (2*r)

def forward (x : RingN r) : ℕ := if x.val = 1 then 2*r+1 else x.val

theorem forward_cast (x : RingN r) : (forward x : RingN r) = x := by
  unfold forward
  split
  next h =>
    rw [Nat.cast_add,ZMod.natCast_self,zero_add,← h,ZMod.natCast_zmod_val]
  · exact ZMod.natCast_zmod_val _

theorem forward_ne_one (x : RingN r) : forward x ≠ 1 := by
  have hn := NeZero.ne (2*r)
  unfold forward
  split <;> omega

omit [NeZero (2*r)] in
theorem forward_min (k : ℕ) (hk : k ≠ 1) :
    forward (k : RingN r) ≤ k := by
  unfold forward
  rw [ZMod.val_natCast]
  split
  next h =>
    have eq := Nat.mod_add_div k (2*r)
    have hq : 0 < k/(2*r) := by
      by_contra ht
      rw [Nat.eq_zero_of_not_pos ht,mul_zero] at eq
      omega
    have le := Nat.le_mul_of_pos_right (2*r) hq
    omega
  · exact Nat.mod_le _ _

theorem forward_add (x y : RingN r) : forward (x+y) ≤ forward x + forward y := by
  have ne : forward x + forward y ≠ 1 := by
    have := forward_ne_one x
    have := forward_ne_one y
    omega
  have le := forward_min (r:=r) _ ne
  rwa [Nat.cast_add,forward_cast,forward_cast] at le

theorem forward_two {x : RingN r} (h : x ≠ 0) : 2 ≤ forward x := by
  have ne := forward_ne_one x
  have hz : forward x ≠ 0 := by
    intro e
    have eq := forward_cast x
    rw [e,Nat.cast_zero] at eq
    exact h eq.symm
  omega

def forwardMetric (r : ℕ) [NeZero (2*r)] : Metric (RingN r) where
  w x := forward x
  zero := by simp [forward]
  pos := by
    intro x h
    exact_mod_cast (show 0 < forward x from lt_of_lt_of_le (by decide) (forward_two h))
  triangle := by
    intro x y
    exact_mod_cast forward_add x y

def parity (r : ℕ) := ZMod.castHom (dvd_mul_right 2 r) (ZMod 2)

theorem cheap_even {x : RingN r} (e : forward x = 2) : parity r x = 0 := by
  have eq := forward_cast x
  rw [e] at eq
  rw [← eq,map_natCast]
  decide

theorem even_starts {l : List (RingN r)} (h : ∀ a ∈ l, forward a = 2)
    {x : RingN r} (hit : Hits ⊥ l x) : parity r x = 0 := by
  induction l generalizing x with
  | nil => exact False.elim hit
  | cons a l ih =>
    rw [Hits] at hit
    rcases hit with hx|hx
    · rw [AddSubgroup.mem_bot.mp hx,map_zero]
    have eq := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) hx
    rwa [map_sub,cheap_even (h a (by simp)),sub_zero] at eq

def advance (l : List (RingN r)) := (l.map forward).sum

theorem advance_cast (l : List (RingN r)) : (advance l : RingN r) = l.sum := by
  induction l with
  | nil => simp [advance]
  | cons x l ih =>
    change ((forward x + advance l : ℕ) : RingN r) = _
    rw [Nat.cast_add,forward_cast,ih,List.sum_cons]

theorem advance_cost (l : List (RingN r)) : cost (forwardMetric r) l = (advance l:ℝ) := by
  induction l with
  | nil => simp [advance,cost]
  | cons x l ih =>
    rw [cost_cons,ih]
    change (forward x:ℝ) + advance l = ((forward x + advance l : ℕ):ℝ)
    rw [Nat.cast_add]

theorem advance_floor (l : List (RingN r)) (ne : 0 ∉ l) :
    2*l.length ≤ advance l ∧
    (advance l = 2*l.length → ∀ x ∈ l, forward x = 2) := by
  induction l with
  | nil => simp [advance]
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at ne
    obtain ⟨le,eq⟩ := ih ne.2
    have h := forward_two (Ne.symm ne.1)
    have e : advance (a::l) = forward a + advance l := rfl
    rw [List.length_cons,e]
    refine ⟨by omega,?_⟩
    intro he x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    exact eq (by omega) x hx

theorem ring_card (r : ℕ) [NeZero (2*r)] : Nat.card (RingN r) = 2*r := by
  rw [Nat.card_eq_fintype_card,ZMod.card]

theorem forward_multiple (hr : 3 ≤ r) {l : List (RingN r)} (h : Cycle ⊥ l) :
    ∃ k : ℕ, 3 ≤ k ∧ cost (forwardMetric r) l = 2*(r:ℝ)*k := by
  have hs := h.size
  rw [AddSubgroup.index_bot,ring_card] at hs
  have h0 := h.no_zero (by rw [ring_card]; omega)
  obtain ⟨le,eq⟩ := advance_floor l h0
  have strict : 2*l.length < advance l := by
    by_contra ht
    have he := even_starts (eq (by omega)) (h.covers 1)
    rw [map_one] at he
    exact one_ne_zero he
  have div : 2*r ∣ advance l :=
    (ZMod.natCast_eq_zero_iff _ _).mp ((advance_cast _).trans h.hamiltonian.2.2)
  obtain ⟨k,ek⟩ := div
  refine ⟨k,?_,?_⟩
  · rw [hs,ek,mul_comm 2 (2*r)] at strict
    exact Nat.lt_of_mul_lt_mul_left strict
  rw [advance_cost,ek]
  push_cast
  ring

theorem forward_lower (hr : 3 ≤ r) {l : List (RingN r)} (h : Cycle ⊥ l) :
    6*(r:ℝ) ≤ cost (forwardMetric r) l := by
  obtain ⟨k,hk,eq⟩ := forward_multiple hr h
  have le : (3:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [Nat.cast_nonneg (α:=ℝ) r]

theorem two_orbit (r : ℕ) [NeZero (2*r)] :
    Function.Injective (fun i : Fin r => (i:ℕ) • (2 : RingN r)) := by
  intro i j h
  have eq (k : Fin r) : ((k:ℕ) • (2 : RingN r)).val = 2*(k:ℕ) := by
    have eq' : (k:ℕ) • (2 : RingN r) = ((2*(k:ℕ):ℕ) : RingN r) := by
      rw [nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
    rw [eq',ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  have he := congrArg ZMod.val h
  change ((i:ℕ) • (2 : RingN r)).val = ((j:ℕ) • (2 : RingN r)).val at he
  rw [eq,eq] at he
  exact Fin.ext (by omega)

omit [NeZero (2*r)] in
theorem small_forward (hr : 3 ≤ r) {k : ℕ} (hk : k = 2 ∨ k = 3) :
    forward (k : RingN r) = k := by
  unfold forward
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega),if_neg (by omega)]

theorem forward_lp (hr : 3 ≤ r) :
    ∃ p, Feasible p ∧ price (forwardMetric r) p = 4*(r:ℝ)+2 := by
  have e2 : forward (2:RingN r) = 2 := by simpa using small_forward hr (k:=2) (.inl rfl)
  have e3 : forward (3:RingN r) = 3 := by simpa using small_forward hr (k:=3) (.inr rfl)
  have ne2 : (2:RingN r) ≠ 0 := by intro h; rw [h] at e2; simp [forward] at e2
  have ne3 : (3:RingN r) ≠ 0 := by intro h; rw [h] at e3; simp [forward] at e3
  refine ⟨stripes r (2:RingN r) 3,stripes_feasible (by omega) ne2 ne3 (two_orbit r) ?_,?_⟩
  · intro S ha hb hs
    have h := hb.add ha.neg
    rw [show (3:RingN r)+ -2 = 1 by ring] at h
    exact h.full hs
  rw [stripe_price,ring_card]
  change ((2*r:ℕ):ℝ)*(weightA r * (forward (2:RingN r):ℝ) +
    weightB r * (forward (3:RingN r):ℝ)) = _
  rw [e2,e3]
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  unfold weightA weightB
  push_cast
  field_simp
  ring


end FormalResearch.Discrete.AbelianTSP
