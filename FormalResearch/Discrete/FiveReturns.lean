import FormalResearch.Discrete.FiveField

/-!
Newton identities and a power-sum proof of the classification for
six distinct elements of the field of order 81. No count of returns
is assumed.
-/
namespace FormalResearch.Discrete.FiveReturns
open FiveField

structure Six where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K

def Six.items (s : Six) : List K := [s.a,s.b,s.c,s.d,s.e,s.f]
def Six.sum (s : Six) (φ : K → K) : K :=
  φ s.a + φ s.b + φ s.c + φ s.d + φ s.e + φ s.f
def Six.p (s : Six) (n : Nat) := s.sum (fun x => x^n)
def Six.poly (s : Six) (t : K) : K :=
  (t-s.a)*(t-s.b)*(t-s.c)*(t-s.d)*(t-s.e)*(t-s.f)
def Six.shift (s : Six) (v : K) : Six :=
  ⟨s.a-v,s.b-v,s.c-v,s.d-v,s.e-v,s.f-v⟩
def Six.prefixZero (s : Six) : Prop :=
  s.p 1 = 0 ∧ s.p 2 = 0 ∧ s.p 4 = 0
def Return (s : Six) : Prop := s.items.Nodup ∧ s.prefixZero

def Six.e₃ (s : Six) : K :=
  s.a*(s.b*(s.c+s.d+s.e+s.f)+s.c*(s.d+s.e+s.f)+s.d*(s.e+s.f)+s.e*s.f) +
  s.b*(s.c*(s.d+s.e+s.f)+s.d*(s.e+s.f)+s.e*s.f) +
  s.c*(s.d*(s.e+s.f)+s.e*s.f) + s.d*s.e*s.f

def Six.e₂ (s : Six) : K := s.p 2 - s.p 1^2
def Six.e₄ (s : Six) : K := s.p 1*s.p 3 - s.e₂*s.p 2 + s.e₃*s.p 1 - s.p 4
def Six.e₅ (s : Six) : K :=
  s.p 1*s.p 4 - s.e₂*s.p 3 + s.e₃*s.p 2 - s.e₄*s.p 1 - s.p 5

set_option maxHeartbeats 2200000 in
theorem expansion (s : Six) (t : K) :
    s.poly t = t^6 - s.p 1*t^5 + s.e₂*t^4 - s.e₃*t^3 +
      s.e₄*t^2 - s.e₅*t + s.poly 0 := by
  unfold Six.poly Six.e₅ Six.e₄ Six.e₂ Six.e₃ Six.p Six.sum
  grind

theorem newton {s : Six} (h : s.prefixZero) (t : K) :
    s.poly t = t^6 - s.e₃*t^3 + s.p 5*t + s.poly 0 := by
  rw [expansion]
  unfold Six.e₅ Six.e₄ Six.e₂
  rw [h.1, h.2.1, h.2.2]
  grind

theorem shift_e₃ (s : Six) (v : K) :
    (s.shift v).e₃ = s.e₃ - v*s.e₂ + v^2*s.p 1 + v^3 := by
  unfold Six.e₃ Six.e₂ Six.p Six.sum Six.shift
  grind

theorem nodup_map {l : List K} (h : l.Nodup) (g : K → K)
    (hg : ∀ x y, g x = g y → x = y) : (l.map g).Nodup := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro e
    obtain ⟨x,hx,he⟩ := List.mem_map.mp e
    exact h.1 ((hg x a he) ▸ hx)

theorem shifted_items (s : Six) (v : K) :
    (s.shift v).items = s.items.map (fun x => x-v) := rfl

theorem shift_return {s : Six} (h : Return s) (v : K) : Return (s.shift v) := by
  have e₁ : (s.shift v).p 1 = s.p 1 := by
    unfold Six.p Six.sum Six.shift
    grind
  have e₂ : (s.shift v).p 2 = s.p 2 + v*s.p 1 := by
    unfold Six.p Six.sum Six.shift
    grind
  have e₄ : (s.shift v).p 4 = s.p 4 - v*(s.p 1)^3 - v^3*s.p 1 := by
    unfold Six.p Six.sum Six.shift
    grind
  constructor
  · rw [shifted_items]
    exact nodup_map h.1 _ (by intros; grind)
  · unfold Six.prefixZero
    rw [e₁,e₂,e₄,h.2.1,h.2.2.1,h.2.2.2]
    grind

def center (s : Six) : K := (-s.e₃)^27

theorem centered {s : Six} (h : Return s) : (s.shift (center s)).e₃ = 0 := by
  rw [shift_e₃]
  unfold Six.e₂ center
  rw [uncube, h.2.1, h.2.2.1]
  grind

theorem product_zero {a b : K} : a*b = 0 ↔ a = 0 ∨ b = 0 := by
  refine ⟨noZero, ?_⟩
  rintro (rfl | rfl) <;> grind

theorem root (s : Six) (x : K) : s.poly x = 0 ↔ x ∈ s.items := by
  have sub (a b : K) : a-b = 0 ↔ a=b := by grind
  simp only [Six.poly, product_zero, sub, Six.items, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc]

def Roots (s : Six) (B C : K) := ∀ x ∈ s.items, x^6 = B*x - C

private theorem sum_eq (s : Six) (φ ψ : K → K)
    (h : ∀ x ∈ s.items, φ x = ψ x) : s.sum φ = s.sum ψ := by
  unfold Six.sum
  rw [h s.a (by simp [Six.items]), h s.b (by simp [Six.items]),
    h s.c (by simp [Six.items]), h s.d (by simp [Six.items]),
    h s.e (by simp [Six.items]), h s.f (by simp [Six.items])]

private theorem combine (s : Six) (φ ψ : K → K) (b c : K) :
    (s.sum fun x => b*φ x - c*ψ x) = b*s.sum φ - c*s.sum ψ := by
  unfold Six.sum
  grind

theorem recurrence {s : Six} {B C : K} (h : Roots s B C) (n : Nat) :
    s.p (n+6) = B*s.p (n+1) - C*s.p n := by
  unfold Six.p
  rw [← combine]
  apply sum_eq
  intro x hx
  rw [pow_add, h x hx, pow_add]
  grind

theorem jump {s : Six} {B C : K} (h : Roots s B C) :
    s.p 28 = B^3*s.p 13 - C^3*s.p 10 := by
  unfold Six.p
  rw [← combine]
  apply sum_eq
  intro x hx
  change x^(10+6*3) = B^3*x^(10+3) - C^3*x^10
  rw [pow_add, pow_mul, h x hx, pow_add]
  grind

theorem frobenius (s : Six) : (s.p 28)^3 = s.p 4 := by
  have cube_sum (φ : K → K) : (s.sum φ)^3 = s.sum (fun x => (φ x)^3) := by
    unfold Six.sum
    grind
  unfold Six.p
  rw [cube_sum]
  apply sum_eq
  intro x _
  rw [← pow_mul]
  change x^(81+3) = x^4
  rw [pow_add, order]
  grind

private theorem slope {s : Six} {B C : K} (h : Roots s B C)
    (hd : s.items.Nodup) : B ≠ 0 := by
  intro hB
  have roots (x : K) (hx : x ∈ s.items) : x^6 = -C := by
    rw [h x hx,hB]
    grind
  have same (x : K) (hx : x ∈ s.items) (ne : s.a ≠ x) : s.a + x = 0 := by
    have eq : s.a^2 = x^2 := by
      apply cube_inj
      rw [← pow_mul, ← pow_mul, roots x hx, roots s.a (by simp [Six.items])]
    have sub : s.a - x ≠ 0 := by grind
    exact (noZero (show (s.a-x)*(s.a+x)=0 by grind)).resolve_left sub
  have first := (List.nodup_cons.mp hd).1
  have second := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1
  have ab : s.a ≠ s.b := fun e => first (by rw [e]; simp)
  have ac : s.a ≠ s.c := fun e => first (by rw [e]; simp)
  have u := same s.b (by simp [Six.items]) ab
  have v := same s.c (by simp [Six.items]) ac
  have bc : s.b = s.c := by grind
  exact second (by rw [bc]; simp)

theorem constant_zero {s : Six} {B C : K} (h : Roots s B C)
    (ret : Return s) (p₅ : s.p 5 = -B) : C = 0 := by
  have hB := slope h ret.1
  obtain ⟨h₁, h₂, h₄⟩ := ret.2
  have h₃ : s.p 3 = 0 := by
    rw [show s.p 3 = (s.p 1)^3 by unfold Six.p Six.sum; grind, h₁]
    decide
  have h₇ : s.p 7 = 0 := by
    rw [recurrence h 1, h₂, h₁]
    grind
  have h₈ : s.p 8 = 0 := by
    rw [recurrence h 2, h₃, h₂]
    grind
  have h₁₃ : s.p 13 = 0 := by
    rw [recurrence h 7, h₈, h₇]
    grind
  have h₁₀ : s.p 10 = -(B*B) := by
    rw [recurrence h 4, p₅, h₄]
    grind
  have h₂₈ : s.p 28 = 0 := cube_inj ((frobenius s).trans (h₄.trans (by decide)))
  rw [jump h, h₁₃, h₁₀] at h₂₈
  have e : C^3 * (B*B) = 0 := by grind
  have hC := (noZero e).resolve_right (fun q => (noZero q).elim hB hB)
  exact cube_inj (hC.trans (by decide))

theorem centered_polynomial {s : Six} (h : Return s) (e : s.e₃ = 0) :
    ∃ B : K, B ≠ 0 ∧ ∀ t, s.poly t = t^6 - B*t := by
  let B := -s.p 5
  have poly (t : K) : s.poly t = t^6 - B*t + s.poly 0 := by
    rw [newton h.2, e]
    unfold B
    grind
  have r : Roots s B (s.poly 0) := by
    intro x hx
    have z := (root s x).mpr hx
    rw [poly] at z
    grind
  have a := slope r h.1
  have b := constant_zero r h (by unfold B; grind)
  exact ⟨B,a,fun t => by rw [poly t, b, Lean.Grind.Semiring.add_zero]⟩

def form (v B t : K) : K := (t-v)^6 - B*(t-v)

theorem shift_poly (s : Six) (v t : K) :
    (s.shift v).poly (t-v) = s.poly t := by
  have f (x : K) : t-v-(x-v) = t-x := by grind
  simp only [Six.poly, Six.shift, f]

theorem form_zero (v B t : K) : form v B t = 0 ↔ t = v ∨ (t-v)^5 = B := by
  have sub (a b : K) : a-b = 0 ↔ a=b := by grind
  rw [show form v B t = (t-v)*((t-v)^5-B) by unfold form; grind,
    product_zero, sub, sub]

theorem normal_form {s : Six} (h : Return s) :
    ∃ u : K, u ≠ 0 ∧ ∀ t : K, s.poly t = form (center s) (u^5) t := by
  let v := center s
  obtain ⟨B,_,at_zero⟩ := centered_polynomial (shift_return h v) (centered h)
  have eq (t : K) : s.poly t = form v B t :=
    (shift_poly s v t).symm.trans (at_zero (t-v))
  have first := (List.nodup_cons.mp h.1).1
  have ab : s.a ≠ s.b := fun e => first (by rw [e]; simp)
  have pick : ∃ t ∈ s.items, t ≠ v := by
    by_cases a : s.a = v
    · exact ⟨s.b, by simp [Six.items], fun b => ab (a.trans b.symm)⟩
    · exact ⟨s.a, by simp [Six.items], a⟩
  obtain ⟨t,ht,ne⟩ := pick
  have r := (root s t).mpr ht
  rw [eq, form_zero] at r
  exact ⟨t-v, by grind, fun x => by rw [r.resolve_left ne]; exact eq x⟩

theorem all_roots {s : Six} (h : Return s) :
    ∃ u : K, u ≠ 0 ∧ ∀ x : K, x ∈ s.items ↔
      x = center s ∨ x-center s ∈ full u := by
  obtain ⟨u,hu,eq⟩ := normal_form h
  exact ⟨u,hu,fun x => by rw [← root, eq, form_zero, orbit hu]⟩

private theorem eval_three (v B x : K) :
    form v B x - form v B 0 - x*(form v B 1 - form v B 0) =
      x^6 - x + (x^3-x)*v^3 := by
  unfold form
  grind

theorem form_unique {v w B D : K} (h : ∀ t, form v B t = form w D t) :
    v = w ∧ B = D := by
  let x := spin 1
  have d : x^3 - x ≠ 0 := by decide +revert
  have hv := eval_three v B x
  rw [h x, h 0, h 1, eval_three w D x] at hv
  have e : v = w := by
    apply cube_inj
    apply cancel d
    grind
  subst w
  have eq := h (v+1)
  unfold form at eq
  exact ⟨rfl, by grind⟩

end FormalResearch.Discrete.FiveReturns
