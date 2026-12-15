import FormalResearch.Discrete.ClockTriples

/-!
# Two ternary coordinates suffice at all uniformities

Use three independent pair masks in the triangle of special roles,
and two independent masks from each remaining role to role 0.
The X constraint uses masks 02 and 12; the Y constraint uses 01
and 12. The trigger enters with opposite signs in X and Y.
-/

noncomputable section
namespace FormalResearch.Discrete.Tight
open Real Finset
open scoped Classical

abbrev Slots (k : ℕ) (α : Type) := α × α × α × (Fin k → α) × (Fin k → α)
abbrev Masks (k : ℕ) (J : Type) := Slots k (PairTable J)
abbrev Tables (k : ℕ) (J : Type) := TripleTable J × Masks k J

variable {k r l : ℕ} [NeZero l] {J : Type} {loc : Role k ≃ Fin r}
variable {u : Fin l → Role k → J}

def response (B : TripleTable J) (M : Masks k J) (x : Role k → J) : Duo :=
  let v := M.2.2.1 (x (core 1),x (core 2))
  let t := B (triple x)
  (M.2.1 (x (core 0),x (core 2)) + v + t + ∑ e, M.2.2.2.1 e (x (extra e),x (core 0)),
   M.1 (x (core 0),x (core 1)) + v - t + ∑ e, M.2.2.2.2 e (x (extra e),x (core 0)))

def output (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (M : Masks k J) :
    Slots k Trice :=
  (pairDiff loc u (core 0) (core 1) M.1,
   pairDiff loc u (core 0) (core 2) M.2.1,
   pairDiff loc u (core 1) (core 2) M.2.2.1,
   fun e => pairDiff loc u (extra e) (core 0) (M.2.2.2.1 e),
   fun e => pairDiff loc u (extra e) (core 0) (M.2.2.2.2 e))

theorem output_add (loc : Role k ≃ Fin r) (u : Fin l → Role k → J) (M N : Masks k J) :
    output loc u (M+N) = output loc u M + output loc u N := by
  simp only [output,Prod.fst_add,Prod.snd_add,Pi.add_apply,pairDiff_add]
  rfl

theorem output_onto (loc : Role k ≃ Fin r) (hl : 2 ≤ l)
    (hu : GoodIDs u) : Function.Surjective (output loc u) := by
  rintro ⟨x,y,z,v,w⟩
  obtain ⟨a,ha⟩ := pairDiff_onto loc hl hu (a:=core 0) (b:=core 1) (by simp [core]) x
  obtain ⟨b,hb⟩ := pairDiff_onto loc hl hu (a:=core 0) (b:=core 2) (by simp [core]) y
  obtain ⟨c,hc⟩ := pairDiff_onto loc hl hu (a:=core 1) (b:=core 2) (by simp [core]) z
  have choose (g : Fin k → Trice) :
      ∃ m : Fin k → PairTable J, ∀ e, pairDiff loc u (extra e) (core 0) (m e) = g e :=
    Classical.axiomOfChoice fun e => pairDiff_onto loc hl hu
      (a:=extra e) (b:=core 0) (by simp [extra,core]) (g e)
  obtain ⟨d,hd⟩ := choose v
  obtain ⟨f,hf⟩ := choose w
  exact ⟨(a,b,c,d,f),by simp [output,ha,hb,hc,hd,hf]⟩

theorem mask_uniform [Fintype J] (loc : Role k ≃ Fin r) (hl : 2 ≤ l)
    (hu : GoodIDs u) :
    (uniform (Masks k J)).map (output loc u) = uniform (Slots k Trice) :=
  uniform_add _ (output_add loc u) (output_onto loc hl hu)

theorem slots_card (k : ℕ) : Fintype.card (Slots k Trice) = 3^(2*k+3) := by
  simp only [Slots,Trice,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin]
  rw [two_mul,pow_add,pow_add]
  ring

def changes (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (B : TripleTable J) (M : Masks k J) (a : Role k) : Duo :=
  (stepDiff loc a (fun h i => (response B M (seen loc u h i)).1),
   stepDiff loc a (fun h i => (response B M (seen loc u h i)).2))

theorem decompose (loc : Role k ≃ Fin r) (u : Fin l → Role k → J)
    (B : TripleTable J) (M : Masks k J) (a : Role k) :
    changes loc u B M a =
      (stepDiff loc a (readPair loc u (core 0) (core 2) M.2.1) +
        stepDiff loc a (readPair loc u (core 1) (core 2) M.2.2.1) +
        stepDiff loc a (readTrigger loc u B) +
        ∑ e, stepDiff loc a (readPair loc u (extra e) (core 0) (M.2.2.2.1 e)),
       stepDiff loc a (readPair loc u (core 0) (core 1) M.1) +
        stepDiff loc a (readPair loc u (core 1) (core 2) M.2.2.1) -
        stepDiff loc a (readTrigger loc u B) +
        ∑ e, stepDiff loc a (readPair loc u (extra e) (core 0) (M.2.2.2.2 e))) := by
  rw [← stepDiff_add,← stepDiff_add,← stepDiff_sum,← stepDiff_add,
    ← stepDiff_add,← stepDiff_sub,← stepDiff_sum,← stepDiff_add]
  unfold changes
  apply Prod.ext <;> dsimp only <;> apply congrArg (stepDiff (l:=l) loc a) <;> funext h i <;>
    simp only [response,Pi.add_apply,Pi.sub_apply,Finset.sum_apply,readPair,readTrigger]

end FormalResearch.Discrete.Tight
