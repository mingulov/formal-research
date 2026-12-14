import FormalResearch.Quantum.Index
import FormalResearch.Quantum.TableT
import FormalResearch.Quantum.TableD
import FormalResearch.Quantum.TableH
import FormalResearch.Quantum.TableG
import FormalResearch.Quantum.TableR
import FormalResearch.Quantum.TableP
import FormalResearch.Quantum.TableS

/-!
# Coordinate checks binding the witnesses to this specific Choi matrix

The table tests are not assumed as numerical side conditions. These
identities evaluate in the kernel over integers and include all indices
of the regrouping, both partial transposes, and each summand in the
unnormalized symmetric compression. The trace is an exact signed sum.
-/

set_option Elab.async false
namespace FormalResearch.Quantum.Data23

open Packed Lift

abbrev Atom := Fin 2 × Fin 3
abbrev Site := A × B

def atom : Atom ≃ Fin 6 := finProdFinEquiv
def site : Site ≃ Fin 36 :=
  (Equiv.prodCongr (finProdFinEquiv (m := 2) (n := 2))
    (finProdFinEquiv (m := 3) (n := 3))).trans finProdFinEquiv
def pairNo : Pair ≃ Fin 90 :=
  (Equiv.prodCongr (Equiv.refl E) (finProdFinEquiv (m := 3) (n := 3))).trans finProdFinEquiv
def rowNo : Row ≃ Fin 144 :=
  (Equiv.prodCongr (finProdFinEquiv (m := 2) (n := 2)) site).trans finProdFinEquiv

def raw {I : Type} {n : ℕ} (e : I ≃ Fin n) (a : ℕ → ℕ) (u v : I) :=
  signed a (e u) (e v)

/-- Exact displayed source matrix, in input-major order. -/
def sourceC : Fin 6 → Fin 6 → ℤ :=
  ![![89,-18,-47,-58,-99,-43],
    ![-18,281,29,45,12,-94],
    ![-47,29,80,40,-8,46],
    ![-58,45,40,211,18,47],
    ![-99,12,-8,18,19,-29],
    ![-43,-94,46,47,-29,220]]

def testEq {I : Type} {n : ℕ} [NeZero n] (e : I ≃ Fin n) (l r : I → I → ℤ) :=
  allBelow n fun i => allBelow n fun j =>
    let x := e.symm (Fin.ofNat n i)
    let y := e.symm (Fin.ofNat n j)
    l x y == r x y

theorem testEq_sound {I : Type} {n : ℕ} [NeZero n] (e : I ≃ Fin n) (l r : I → I → ℤ)
    (h : testEq e l r = true) : ∀ i j, l i j = r i j := by
  intro i j
  have eq := (allBelow_iff n _).mp ((allBelow_iff n _).mp h _ (e i).isLt) _ (e j).isLt
  have reduce (x : Fin n) : Fin.ofNat n x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  simpa only [reduce,Equiv.symm_apply_apply,beq_iff_eq] using eq

theorem source_checked : ∀ i j : Fin 6, signed aC i j = sourceC i j := by decide +kernel

theorem one_checked : ∀ u v : Atom, raw atom aC u v =
    raw atom aD u v + raw atom aT (u.1,v.2) (v.1,u.2) := by
  apply testEq_sound atom
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem square_checked : ∀ u v : Site, raw site aW u v =
    raw atom aC (u.1.1,u.2.1) (v.1.1,v.2.1) *
    raw atom aC (u.1.2,u.2.2) (v.1.2,v.2.2) := by
  apply testEq_sound site
  decide +kernel

set_option maxHeartbeats 10000000 in
theorem transpose_checked : ∀ u v : Site, raw site aG u v =
    raw site aH (u.1,v.2) (v.1,u.2) := by
  apply testEq_sound site
  decide +kernel

def term (u v : Row) : ℤ :=
  (if u.1 = v.1 then raw site aW u.2 v.2 else 0) -
    raw rowNo aS (v.1,u.2) (u.1,v.2)

def collect (p : Pair) (f : Row → ℤ) : ℤ :=
  f (first p) + if singlePair p.1 then 0 else f (second p)

def lhs (p q : Pair) := collect p fun i => collect q fun j => term i j
def rhs (p q : Pair) := raw pairNo aP p q + raw pairNo aR (p.1,q.2) (q.1,p.2)


def testBand (i : ℕ) := allBelow 9 fun b => allBelow 90 fun j =>
  let p : Pair := (Fin.ofNat 10 i, (finProdFinEquiv (m := 3) (n := 3)).symm (Fin.ofNat 9 b))
  let q := pairNo.symm (Fin.ofNat 90 j)
  lhs p q == rhs p q

set_option maxHeartbeats 6000000

theorem testBand0 : testBand 0 = true := by decide +kernel
theorem testBand1 : testBand 1 = true := by decide +kernel
theorem testBand2 : testBand 2 = true := by decide +kernel
theorem testBand3 : testBand 3 = true := by decide +kernel
theorem testBand4 : testBand 4 = true := by decide +kernel
theorem testBand5 : testBand 5 = true := by decide +kernel
theorem testBand6 : testBand 6 = true := by decide +kernel
theorem testBand7 : testBand 7 = true := by decide +kernel
theorem testBand8 : testBand 8 = true := by decide +kernel
theorem testBand9 : testBand 9 = true := by decide +kernel

theorem band_all : allBelow 10 testBand = true := by
  simp only [allBelow,testBand0,testBand1,testBand2,testBand3,testBand4,testBand5,testBand6,testBand7,testBand8,testBand9,Bool.and_self]

theorem lift_checked : ∀ p q : Pair, lhs p q = rhs p q := by
  rintro ⟨i,b⟩ q
  let e := finProdFinEquiv (m := 3) (n := 3)
  have row := (allBelow_iff _ _).mp band_all i.val i.isLt
  have slice := (allBelow_iff _ _).mp row (e b).val (e b).isLt
  have result := (allBelow_iff _ _).mp slice (pairNo q).val (pairNo q).isLt
  have reduce {n : ℕ} [NeZero n] (x : Fin n) : Fin.ofNat n x.val = x :=
    Fin.ext (Nat.mod_eq_of_lt x.isLt)
  unfold e at result
  simpa only [reduce,Equiv.symm_apply_apply,beq_iff_eq] using result

def subtotal : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => subtotal n f + f n

theorem subtotal_fin (n : ℕ) (f : ℕ → ℤ) :
    subtotal n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [subtotal]
  | succ n ih => rw [subtotal,Finset.sum_range_succ,ih]

theorem traceH_checked : subtotal 36 (fun i => signed aH i i) = 1000718 := by decide +kernel

set_option maxHeartbeats 10000000 in
theorem traceWH_checked :
    subtotal 36 (fun i => subtotal 36 fun j => signed aW i j * signed aH j i) =
      -69222129 := by decide +kernel

end FormalResearch.Quantum.Data23
