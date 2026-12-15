import FormalResearch.Discrete.ClockHost

/-!
# Relabelling the entire vertex assignment

Roles and IDs are shared across copies. Separating them from all
the phase variables is a bijection on *all* assignments. If the role
array is not repeated rainbow, no table can make this a homomorphism.
-/

noncomputable section
set_option synthInstance.maxSize 512
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

abbrev Layout (l r : ℕ) (X : Type) := Fin l → Fin r → X

variable {k r m q l : ℕ} {J : Type} [Fintype J] {W : Type} [Readout W k J] {T : Fin q → W}

def assemble (z : Layout l r (Role k)) (x : Layout l r J) (Y : Codes q l r) :
    Layout l r (Vertex k q J) := fun i j => (z i j,x i j,fun t => Y t i j)

def rearrange (l r k q : ℕ) (J : Type) :
    Layout l r (Role k) × Layout l r J × Codes q l r ≃ Layout l r (Vertex k q J) where
  toFun a := assemble a.1 a.2.1 a.2.2
  invFun v := (fun i j => (v i j).1,fun i j => (v i j).2.1,fun t i j => (v i j).2.2 t)
  left_inv _ := rfl
  right_inv _ := rfl

def Pass (T : Fin q → W) (z : Layout (m+2) r (Role k)) (x : Layout (m+2) r J)
    (Y : Codes q (m+2) r) := Windows (ordered r (graph T)) m (assemble z x Y)

def byRole (loc : Role k ≃ Fin r) (x : Layout l r J) (i : Fin l) (a : Role k) :=
  x i (loc a)

def Positioned (loc : Role k ≃ Fin r) (z : Layout l r (Role k)) := ∀ i a, z i (loc a) = a

variable {z : Layout (m+2) r (Role k)} {x : Layout (m+2) r J} {Y : Codes q (m+2) r}

theorem Pass.positioned (hr : r = k+3) (h : Pass T z x Y) : ∃ loc, Positioned loc z :=
  fixed_roles hr h

theorem Pass.consistent {loc : Role k ≃ Fin r} (hz : Positioned loc z) (h : Pass T z x Y) :
    ∀ t, Consistent loc (byRole loc x) (T t) (Y t) := by
  intro t i d hd
  let v := mixedWord (assemble z x Y i) (assemble z x Y (i+1)) d
  have roles : ∀ a, (v (loc a)).1 = a := by
    intro a
    unfold v mixedWord
    split <;> exact hz _ a
  have e := edge_response loc (ordered_all (role_size loc) h i d hd) roles t
  have phases : (fun j => (v j).2.2 t) = mixedWord (Y t i) (Y t (i+1)) d := by
    funext j
    unfold v mixedWord
    split <;> rfl
  have ids : (fun a => (v (loc a)).2.1) = seen loc (byRole loc x) d i := by
    funext a
    unfold v mixedWord seen
    split <;> rfl
  rw [← phases,← ids]
  exact e

def NoCollision (x : Layout l r J) := ∀ j, Function.Injective (fun i => x i j)

def passRate (T : Fin q → W) (z : Layout (m+2) r (Role k)) (x : Layout (m+2) r J) :=
  (uniform (Codes q (m+2) r)).mass (Pass T z x)

theorem clean_rate (hr : r = k+3) (z : Layout (m+2) r (Role k))
    (hx : NoCollision x) {p : Law Trice} (hp : Tuned m p) (q : ℕ) :
    (trials q k J p).av (fun T => passRate T z x) ≤ (clockFactor / 9^(r*(m+2)))^q := by
  by_cases e : ∃ loc, Positioned loc z
  · obtain ⟨loc,hz⟩ := e
    have hu : GoodIDs (byRole loc x) := fun a => hx (loc a)
    refine le_trans ?_ (repeat_bound loc hu hp q)
    exact Law.av_le _ fun T => Law.mass_le _ fun Y h => Pass.consistent hz h
  have a : ∀ T : Repeats q k J, passRate T z x = 0 := by
    intro T
    exact Law.mass_empty _ fun Y h => e (Pass.positioned hr h)
  simp_rw [a,Law.av_const]
  have := clockFactor_pos
  positivity

theorem labeled_rate [Nonempty J] (hr : r = k+3) (T : Fin q → W) (m : ℕ) :
    (cycleHoms r m (graph T):ℝ) / (Fintype.card (Vertex k q J):ℝ)^((m+2)*r) =
    (uniform (Layout (m+2) r (Role k))).av (fun z =>
      (uniform (Layout (m+2) r J)).av (passRate T z)) := by
  have e : cycleHoms r m (graph T) = homCount (ordered r (graph T)) m := by
    let : NeZero r := ⟨by omega⟩
    exact Fintype.card_congr (Equiv.subtypeEquiv (blocks m r (Vertex k q J))
      (flat_iff (graph T)))
  have d := mass_uniform (Windows (ordered r (graph T)) m)
  rw [← uniform_equiv (rearrange (m+2) r k q J),Law.mass_map,← independent_uniform,
    ← independent_uniform,Law.independent_mass] at d
  simp only [Law.independent_mass] at d
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
    ← pow_mul,Nat.cast_pow,Nat.mul_comm] at d
  rw [e]
  exact d.symm

end FormalResearch.Discrete.Tight
