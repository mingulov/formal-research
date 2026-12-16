import FormalResearch.Discrete.FiveCycle

/-!
A concrete field of 81 elements on the sum-zero subspace of five ternary
coordinates. Multiplication is cyclic convolution. The fifth coordinate
is forced; the unit has all coordinates equal to 1 except for a leading
2. Left rotation is multiplication by the rotation of this unit.
-/
namespace FormalResearch.Discrete.FiveField
open FiveCycle

local instance : NatCast F := Lean.Grind.Semiring.natCast
local instance : IntCast F := Lean.Grind.Ring.intCast

structure K where
  vec : V
  deriving DecidableEq

private theorem ext {x y : K}
    (h₀ : x.vec.1 = y.vec.1) (h₁ : x.vec.2.1 = y.vec.2.1)
    (h₂ : x.vec.2.2.1 = y.vec.2.2.1) (h₃ : x.vec.2.2.2 = y.vec.2.2.2) :
    x = y := congrArg K.mk (Prod.ext h₀ (Prod.ext h₁ (Prod.ext h₂ h₃)))

def conv (a b : V) : V :=
  let x := a.1
  let y := a.2.1
  let t := a.2.2.1
  let w := a.2.2.2
  let u := last a
  let i := b.1
  let j := b.2.1
  let k := b.2.2.1
  let l := b.2.2.2
  let n := last b
  (x*i+y*n+t*l+w*k+u*j, x*j+y*i+t*n+w*l+u*k,
    x*k+y*j+t*i+w*n+u*l, x*l+y*k+t*j+w*i+u*n)

def scalar (t : F) : K := ⟨(-t,t,t,t)⟩

instance : Add K := ⟨fun a b => ⟨plus a.vec b.vec⟩⟩
instance : Mul K := ⟨fun a b => ⟨conv a.vec b.vec⟩⟩
instance : Neg K :=
  ⟨fun a => ⟨(-a.vec.1,-a.vec.2.1,-a.vec.2.2.1,-a.vec.2.2.2)⟩⟩
instance : Sub K := ⟨fun a b => a + -b⟩
instance : NatCast K := ⟨fun n => scalar (n : F)⟩
instance (n : Nat) : OfNat K n := ⟨(n : K)⟩
instance : IntCast K := ⟨fun i => scalar (i : F)⟩
instance : SMul Nat K := ⟨fun n x => (n : K)*x⟩
instance : SMul Int K := ⟨fun i x => (i : K)*x⟩
instance : HPow K Nat K := ⟨fun x n => Nat.rec (1 : K) (fun _ r => r*x) n⟩

private theorem add_vec (x y : K) : (x+y).vec = plus x.vec y.vec := rfl
private theorem mul_vec (x y : K) : (x*y).vec = conv x.vec y.vec := rfl
private theorem neg_vec (x : K) :
    (-x).vec = (-x.vec.1,-x.vec.2.1,-x.vec.2.2.1,-x.vec.2.2.2) := rfl
private theorem zero_vec : (0 : K).vec = (0,0,0,0) := rfl
private theorem one_vec : (1 : K).vec = (2,1,1,1) := rfl
set_option maxHeartbeats 1500000 in
instance : Lean.Grind.CommRing K where
  add_zero := by
    intro a
    apply ext <;> simp only [add_vec, zero_vec, plus] <;> grind
  add_comm := by
    intro a b
    apply ext <;> simp only [add_vec, plus] <;> grind
  add_assoc := by
    intro a b c
    apply ext <;> simp only [add_vec, plus] <;> grind
  mul_comm := by
    intro a b
    apply ext <;> simp only [mul_vec, conv, last] <;> grind
  mul_assoc := by
    intro a b c
    apply ext <;> simp only [mul_vec, conv, last] <;> grind
  one_mul := by
    intro a
    apply ext <;> simp only [mul_vec, one_vec, conv, last] <;> grind
  right_distrib := by
    intro a b c
    apply ext <;> simp only [mul_vec, add_vec, conv, last, plus] <;> grind
  mul_zero := by
    intro a
    apply ext <;> simp only [mul_vec, zero_vec, conv, last] <;> grind
  mul_one := by
    intro a
    apply ext <;> simp only [mul_vec, one_vec, conv, last] <;> grind
  left_distrib := by
    intro a b c
    apply ext <;> simp only [mul_vec, add_vec, conv, last, plus] <;> grind
  zero_mul := by
    intro a
    apply ext <;> simp only [mul_vec, zero_vec, conv, last] <;> grind
  pow_zero := by intros; rfl
  pow_succ := by intros; rfl
  ofNat_succ := by
    intro n
    change scalar ((n + 1 : Nat) : F) = scalar (n : F) + 1
    apply ext <;> simp only [add_vec, one_vec, plus, scalar] <;> grind
  neg_add_cancel := by
    intro a
    apply ext <;> simp only [add_vec, neg_vec, zero_vec, plus] <;> grind
  sub_eq_add_neg := by intros; rfl
  neg_zsmul := by
    intro i a
    change scalar ((-i : Int) : F) * a = -(scalar (i : F) * a)
    apply ext <;> simp only [neg_vec, mul_vec, conv, scalar, last] <;> grind
  intCast_neg := by
    intro i
    change scalar ((-i : Int) : F) = -scalar (i : F)
    apply ext <;> simp only [neg_vec, scalar] <;> grind

instance : Lean.Grind.IsCharP K 3 where
  ofNat_ext_iff := by
    intro x y
    change scalar (x : F) = scalar (y : F) ↔ x % 3 = y % 3
    constructor
    · exact fun h => congrArg (fun k : K => k.vec.2.1.val) h
    · exact fun h => congrArg scalar (Fin.ext h)

def fr (x : K) : K :=
  ⟨(x.vec.1,x.vec.2.2.1,last x.vec,x.vec.2.1)⟩

set_option maxHeartbeats 3000000 in
private theorem concrete_cube (x : K) : x*x*x = fr x :=
  (by decide : ∀ a b d e : F, let y : K := ⟨(a,b,d,e)⟩
                              y*y*y = fr y)
    x.vec.1 x.vec.2.1 x.vec.2.2.1 x.vec.2.2.2

theorem cube (x : K) : x^3 = fr x :=
  (show x^3 = x*x*x by grind).trans (concrete_cube x)

theorem period (x : K) : fr (fr (fr (fr x))) = x :=
  (by decide : ∀ a b d e : F, fr (fr (fr (fr ⟨(a,b,d,e)⟩))) = ⟨(a,b,d,e)⟩)
    x.vec.1 x.vec.2.1 x.vec.2.2.1 x.vec.2.2.2

theorem cube_inj {x y : K} (h : x^3 = y^3) : x = y := by
  rw [cube,cube] at h
  rw [← period x, ← period y, h]

theorem rotate_mul (x : K) : ⟨rot (1 : K).vec⟩ * x = (⟨rot x.vec⟩ : K) := by
  apply ext <;> simp only [mul_vec, one_vec, conv, rot, last] <;> grind

def norm (x : K) : K := (x * fr x) * (fr (fr x) * fr (fr (fr x)))

set_option maxHeartbeats 5000000 in
private theorem norm_value (x : K) : x = 0 ∨ norm x = 1 ∨ norm x = -1 :=
  (by decide : ∀ a b d e : F, let y : K := ⟨(a,b,d,e)⟩
                              y = 0 ∨ norm y = 1 ∨ norm y = -1)
    x.vec.1 x.vec.2.1 x.vec.2.2.1 x.vec.2.2.2

def inv (x : K) : K :=
  fr x * (fr (fr x) * fr (fr (fr x))) * norm x

theorem inv_right {x : K} (h : x ≠ 0) : x * inv x = 1 := by
  have sq : x * inv x = norm x * norm x := by
    unfold inv norm
    grind
  rw [sq]
  rcases norm_value x with h'|h'|h'
  · exact (h h').elim
  · rw [h']; decide
  · rw [h']; decide

theorem field :
    (0 : K) ≠ 1 ∧ ∀ x : K, x ≠ 0 → ∃ y : K, x*y = 1 :=
  ⟨by decide, fun x hx => ⟨inv x, inv_right hx⟩⟩

theorem cancel {x y z : K} (h : x ≠ 0) (e : x*y = x*z) : y = z := by
  have r := inv_right h
  calc
    y = inv x * (x*y) := by grind
    _ = inv x * (x*z) := by rw [e]
    _ = z := by grind

theorem noZero {x y : K} (h : x*y = 0) : x = 0 ∨ y = 0 := by
  by_cases e : x = 0
  · exact .inl e
  · exact .inr (cancel e (h.trans (by grind)))

theorem pow_add (x : K) (m n : Nat) : x^(m+n) = x^m*x^n := by
  induction n with
  | zero => exact (Lean.Grind.Semiring.mul_one _).symm
  | succ n ih =>
    change x^(m+n)*x = x^m*(x^n*x)
    rw [ih, Lean.Grind.Semiring.mul_assoc]

theorem pow_mul (x : K) (m n : Nat) : x^(m*n) = (x^m)^n := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [Nat.mul_succ, pow_add, ih]
    rfl

theorem order (x : K) : x^81 = x := by
  change x^(((3*3)*3)*3) = x
  rw [pow_mul, pow_mul, pow_mul, cube, cube, cube, cube, period]

theorem uncube (x : K) : (x^27)^3 = x := by
  rw [← pow_mul]
  exact order x

def spin (x : K) : K := ⟨rot x.vec⟩
def full (x : K) := [x, spin x, spin (spin x), spin (spin (spin x)),
  spin (spin (spin (spin x)))]

theorem spin_mul (x y : K) : spin (x*y) = spin x*y := by
  unfold spin
  rw [← rotate_mul (x*y), ← rotate_mul x, Lean.Grind.Semiring.mul_assoc]

theorem spin_order (x : K) : spin (spin (spin (spin (spin x)))) = x :=
  congrArg K.mk (rotation x.vec)

set_option maxHeartbeats 3000000 in
private theorem fifthAux (x : K) : fr x*x*x = 1 ↔ x ∈ full 1 :=
  (by decide : ∀ a b d e : F, let y : K := ⟨(a,b,d,e)⟩
                              fr y*y*y = 1 ↔ y ∈ full 1)
    x.vec.1 x.vec.2.1 x.vec.2.2.1 x.vec.2.2.2

theorem fifth (x : K) : x^5 = 1 ↔ x ∈ full 1 := by
  rw [show x^5 = x^3*x*x by rfl, cube, fifthAux]

theorem fifth_spin (x : K) : (spin x)^5 = x^5 := by
  have h : (spin 1)^5 = 1 := (fifth _).mpr (by simp [full])
  have e : spin x = spin 1*x := (rotate_mul x).symm
  rw [e, show (spin 1*x)^5 = (spin 1)^5*x^5 by grind, h, Lean.Grind.Semiring.one_mul]

theorem orbit {x u : K} (hu : u ≠ 0) : x^5 = u^5 ↔ x ∈ full u := by
  constructor
  · intro h
    have r := inv_right hu
    have e : (x*inv u)^5 = 1 := by
      rw [show (x*inv u)^5 = x^5*(inv u)^5 by grind, h,
        show u^5*(inv u)^5 = (u*inv u)^5 by grind, r]
      decide
    have t : ((full 1).map (fun y => y*u)) = full u := by
      simp only [full, List.map, ← spin_mul, Lean.Grind.Semiring.one_mul]
    have p := List.mem_map_of_mem (f := fun y => y*u) ((fifth _).mp e)
    rw [t] at p
    change x*inv u*u ∈ full u at p
    rwa [show x*inv u*u=x by grind] at p
  · intro h
    simp only [full, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp only [fifth_spin]

private theorem inv_inv (x : K) : inv (inv x) = x := by
  by_cases h : x = 0
  · rw [h]; decide
  · have r := inv_right h
    have hx : inv x ≠ 0 := by
      intro h'
      rw [h', Lean.Grind.Semiring.mul_zero] at r
      exact field.1 r
    apply cancel hx
    rw [inv_right hx, Lean.Grind.CommSemiring.mul_comm, r]

/-- An explicit field structure, independent of any library finite-field
construction. The underlying points are just the 3⁴ free coordinates. -/
@[instance_reducible] def fieldStructure : Lean.Grind.Field K :=
  letI : Inv K := ⟨inv⟩
  letI : Div K := ⟨fun a b => a * inv b⟩
  letI : HPow K Int K := ⟨fun x i => match i with
    | .ofNat n => x^n
    | .negSucc n => inv (x^(n+1))⟩
  { div_eq_mul_inv := by intros; rfl
    zero_ne_one := field.1
    inv_zero := by decide
    mul_inv_cancel := inv_right
    zpow_zero := by intro; rfl
    zpow_succ := by
      intro x n
      change x^(n+1) = x^n*x
      rfl
    zpow_neg := by
      intro x n
      cases n with
      | ofNat m =>
        cases m with
        | zero => exact (show (1:K) = inv 1 by decide)
        | succ m => rfl
      | negSucc m => exact (inv_inv (x^(m+1))).symm }

end FormalResearch.Discrete.FiveField
