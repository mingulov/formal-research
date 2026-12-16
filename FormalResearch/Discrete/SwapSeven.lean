import Init

/-!
A concrete prime-field example separating a projective point-set
equivalence from affine graph equivalence. Fin 7 has the usual residue
operations. The two functions below are polynomials, not lookup tables.
All finite calculations use kernel reduction.
-/
namespace FormalResearch.Discrete.SwapSeven

abbrev K := Fin 7
-- The explicit constructors keep numeral proofs inside pure reduction.
abbrev n0 : K := ⟨0, by decide⟩
abbrev n1 : K := ⟨1, by decide⟩
abbrev n2 : K := ⟨2, by decide⟩
abbrev n3 : K := ⟨3, by decide⟩
abbrev n4 : K := ⟨4, by decide⟩
abbrev n5 : K := ⟨5, by decide⟩
abbrev n6 : K := ⟨6, by decide⟩

abbrev Pt := K × K
abbrev V := K × K × K
abbrev Mat := V × V × V

def fifth (x : K) : K := (x*x)*(x*x)*x

/-- Sanity checks for the concrete field model; no field hypothesis
is passed to any subsequent result. -/
theorem field_laws :
    n0 ≠ n1 ∧
    (∀ x : K, x + n0 = x ∧ x + (-x) = n0 ∧ x*n1 = x ∧
      (x ≠ n0 → x*fifth x = n1)) ∧
    (∀ x y : K, x + y = y + x ∧ x*y = y*x ∧ x - y = x + (-y)) ∧
    (∀ x y z : K, x + (y + z) = (x + y) + z ∧ x*(y*z) = (x*y)*z ∧
      x*(y+z) = x*y+x*z) := by
  decide

/-- Inversion away from zero, with exceptional value −1. -/
def B (x : K) : K := fifth x + x*fifth x - n1

/-- Squaring away from zero, with exceptional value −1. -/
def A (x : K) : K := x*x + x*fifth x - n1

theorem polynomial_values : A n0 = n6 ∧ B n0 = n6 ∧
    ∀ x : K, x ≠ n0 → A x = x*x ∧ x*B x = n1 := by
  decide

/-- The first seven columns are the graph; the last is vertical infinity. -/
def column (f : K → K) (i : Fin 8) : V :=
  if h : i.val < 7 then
    let x : K := ⟨i.val, h⟩
    (x, f x, n1)
  else (n0, n1, n0)

def dot (r p : V) : K := r.1*p.1 + r.2.1*p.2.1 + r.2.2*p.2.2

def act (M : Mat) (p : V) : V := (dot M.1 p, dot M.2.1 p, dot M.2.2 p)

def scale (a : K) (p : V) : V := (a*p.1, a*p.2.1, a*p.2.2)

def det (M : Mat) : K :=
  let (a,b,c) := M.1
  let (d,e,f) := M.2.1
  let (g,h,i) := M.2.2
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

/-- An invertible 3×3 matrix takes the first ray set onto the second.
The two directions are stated separately; cardinality is not assumed. -/
def ProjectiveEquivalent (f g : K → K) : Prop :=
  ∃ M : Mat, det M ≠ n0 ∧
    (∀ i : Fin 8, ∃ j : Fin 8, ∃ a : K,
      a ≠ n0 ∧ act M (column f i) = scale a (column g j)) ∧
    (∀ j : Fin 8, ∃ i : Fin 8, ∃ a : K,
      a ≠ n0 ∧ act M (column f i) = scale a (column g j))

/-- The matrix sending the eight columns of B to those of A up to scale. -/
def Q : Mat := ((n0,n6,n6),(n0,n1,n0),(n1,n1,n2))

def Qinv : Mat := ((n2,n1,n1),(n0,n1,n0),(n6,n6,n0))

theorem matrix_inverse : det Q = n1 ∧ ∀ x y z : K,
    act Qinv (act Q (x,y,z)) = (x,y,z) ∧
    act Q (act Qinv (x,y,z)) = (x,y,z) := by
  decide

-- On the eight columns this permutation is (1 3 5)(6 7).
private def target (i : Fin 8) : Fin 8 :=
  match i.val with
  | 1 => ⟨3, by decide⟩
  | 3 => ⟨5, by decide⟩
  | 5 => ⟨1, by decide⟩
  | 6 => ⟨7, by decide⟩
  | 7 => ⟨6, by decide⟩
  | _ => i

private def source (j : Fin 8) : Fin 8 :=
  target (target (target (target (target j))))

private def factor (i : Fin 8) : K :=
  let v := act Q (column B i)
  if v.2.2 = n0 then v.2.1 else v.2.2

theorem projective : ProjectiveEquivalent B A := by
  have matched : ∀ i, factor i ≠ n0 ∧
      act Q (column B i) = scale (factor i) (column A (target i)) := by decide
  have onto : ∀ j, target (source j) = j := by decide
  refine ⟨Q, by decide, fun i => ⟨target i, factor i, matched i⟩, ?_⟩
  intro j
  have h := matched (source j)
  rw [onto j] at h
  exact ⟨source j, factor (source j), h⟩

def plus (P R : Pt) : Pt := (P.1 + R.1, P.2 + R.2)
def smul (a : K) (P : Pt) : Pt := (a*P.1, a*P.2)
abbrev On (f : K → K) (P : Pt) : Prop := P.2 = f P.1

/-- An arbitrary bijective affine transformation of the prime-field
plane, with linear part L, carries the first graph onto the second. -/
def CCZEquivalent (f g : K → K) : Prop :=
  ∃ T L : Pt → Pt,
    (∀ x y, L (plus x y) = plus (L x) (L y)) ∧
    (∀ a x, L (smul a x) = smul a (L x)) ∧
    (∀ x y, T (plus x y) = plus (T x) (L y)) ∧
    (∀ x y, T x = T y → x = y) ∧
    (∀ y, ∃ x, T x = y) ∧
    (∀ x, On f x ↔ On g (T x))

/-- The ordinary root is (b−a²)/(2a). At the two exceptional inputs
the increments are a²+1 and −a²−1; at most one can be b over F₇. -/
theorem atMostTwo : ∀ a b x : K, a ≠ n0 → A x + b = A (x+a) →
    x = (b-a*a)*fifth (n2*a) ∨ x = (if b = a*a+n1 then n0 else -a) := by
  decide

private theorem two_slots {x y z u v : K}
    (hx : x=u ∨ x=v) (hy : y=u ∨ y=v) (hz : z=u ∨ z=v) :
    x=y ∨ x=z ∨ y=z := by
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz
  all_goals
    first
    | exact Or.inl (hx.trans hy.symm)
    | exact Or.inr (Or.inl (hx.trans hz.symm))
    | exact Or.inr (Or.inr (hy.trans hz.symm))

private theorem on_ext {P R : Pt} (h : On A P) (k : On A R) (e : P.1 = R.1) :
    P = R :=
  Prod.ext e (h.trans ((congrArg A e).trans k.symm))

theorem noThree {P R S d : Pt}
    (hP : On A P) (hR : On A R) (hS : On A S)
    (hdP : On A (plus P d)) (hdR : On A (plus R d)) (hdS : On A (plus S d))
    (hne : plus P d ≠ P) : P=R ∨ P=S ∨ R=S := by
  have hn : d.1 ≠ n0 := by
    intro h
    apply hne
    apply on_ext hdP hP
    change P.1 + d.1 = P.1
    rw [h]
    exact (by decide : ∀ x : K, x + n0 = x) P.1
  have roots (X : Pt) (h : On A X) (k : On A (plus X d)) :
      X.1 = (d.2-d.1*d.1)*fifth (n2*d.1) ∨
      X.1 = (if d.2 = d.1*d.1+n1 then n0 else -d.1) := by
    change X.2 + d.2 = A (X.1+d.1) at k
    rw [h] at k
    exact atMostTwo d.1 d.2 X.1 hn k
  rcases two_slots (roots P hP hdP) (roots R hR hdR) (roots S hS hdS) with e | e | e
  · exact Or.inl (on_ext hP hR e)
  · exact Or.inr (Or.inl (on_ext hP hS e))
  · exact Or.inr (Or.inr (on_ext hR hS e))

/-- The obstruction only needs injectivity, graph inclusion and
preservation of translations. -/
theorem noEmbedding (T L : Pt → Pt)
    (step : ∀ x y, T (plus x y) = plus (T x) (L y))
    (inj : ∀ x y, T x = T y → x = y)
    (maps : ∀ x, On B x → On A (T x)) : False := by
  let P : Pt := (n0,n6)
  let R : Pt := (n2,n4)
  let S : Pt := (n3,n5)
  let d : Pt := (n2,n5)
  have moved (X : Pt) (h : On B (plus X d)) : On A (plus (T X) (L d)) := by
    rw [← step]
    exact maps _ h
  have ne : plus (T P) (L d) ≠ T P := by
    rw [← step]
    intro e
    exact (by decide : plus P d ≠ P) (inj _ _ e)
  have h := noThree (maps P (by decide)) (maps R (by decide))
    (maps S (by decide)) (moved P (by decide)) (moved R (by decide))
    (moved S (by decide)) ne
  rcases h with e | e | e
  · exact (by decide : P ≠ R) (inj _ _ e)
  · exact (by decide : P ≠ S) (inj _ _ e)
  · exact (by decide : R ≠ S) (inj _ _ e)

theorem notCCZ : ¬ CCZEquivalent B A := by
  rintro ⟨T, L, _, _, step, inj, _, maps⟩
  exact noEmbedding T L step inj (fun x => (maps x).mp)

theorem witness : ProjectiveEquivalent B A ∧ ¬ CCZEquivalent B A :=
  ⟨projective, notCCZ⟩

theorem separation :
    ∃ f g : K → K, ProjectiveEquivalent f g ∧ ¬ CCZEquivalent f g :=
  ⟨B, A, witness⟩

end FormalResearch.Discrete.SwapSeven
