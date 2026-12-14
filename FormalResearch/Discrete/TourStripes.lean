import FormalResearch.Discrete.TourCuts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Feasible fractional solutions on two generators

All proper nonempty cuts are checked, not just subgroup cosets.
If a boundary vanishes in one direction, translate a boundary in
the other direction around that orbit.
-/

noncomputable section
namespace FormalResearch.Discrete.AbelianTSP

variable {G : Type} [AddCommGroup G]

open Classical

variable [Fintype G]
variable {p : Arcs G} {S : Set G} {a b x : G} {r : ℕ}

def Holds (S : Set G) (a : G) := ∀ x, x ∈ S → x+a ∈ S

def Leaves (S : Set G) (a x : G) := x ∈ S ∧ x+a ∉ S

def exits (S : Set G) (a : G) := ∑ x : G, if Leaves S a x then (1:ℝ) else 0

omit [Fintype G] in
theorem Holds.add (ha : Holds S a) (hb : Holds S b) : Holds S (a+b) := by
  intro x hx
  rw [← add_assoc]
  exact hb _ (ha _ hx)

omit [Fintype G] in
theorem Holds.nsmul (ha : Holds S a) (n : ℕ) : Holds S (n • a) := by
  induction n with
  | zero => intro x hx; simpa using hx
  | succ n ih => rw [succ_nsmul]; exact ih.add ha

theorem Holds.neg (ha : Holds S a) : Holds S (-a) := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have h : (Nat.card G-1) • a = -a := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul,Nat.sub_add_cancel pos]
    exact card_nsmul_eq_zero'
  rw [← h]
  exact ha.nsmul _

theorem Leaves.shift (h : Leaves S a x) (hb : Holds S b) : Leaves S a (x+b) := by
  refine ⟨hb _ h.1,fun k => h.2 ?_⟩
  have hm := hb.neg _ k
  rwa [show x+b+a+ -b = x+a by abel] at hm

omit [Fintype G] in
theorem some_exit (h : ¬ Holds S a) : ∃ x, Leaves S a x := by
  unfold Holds at h
  push Not at h
  exact h

theorem exits_nonneg (S : Set G) (a : G) : 0 ≤ exits S a := by
  apply Finset.sum_nonneg
  intro x _
  split <;> norm_num

theorem exits_lb {n : ℕ} (f : Fin n → G) (inj : Function.Injective f)
    (h : ∀ i, Leaves S a (f i)) : (n:ℝ) ≤ exits S a := by
  let T := Finset.univ.image f
  have size : T.card = n := by simp [T,Finset.card_image_of_injective _ inj]
  have sub : (∑ x ∈ T, if Leaves S a x then (1:ℝ) else 0) ≤ exits S a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
      intro _ _ _; split <;> norm_num)
  have eq : (∑ x ∈ T, if Leaves S a x then (1:ℝ) else 0) = ∑ _x ∈ T, (1:ℝ) := by
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [if_pos (h i)]
  rw [eq] at sub
  simpa [size] using sub

theorem Leaves.single (h : Leaves S a x) : 1 ≤ exits S a := by
  simpa using exits_lb (n:=1) (fun _ => x) (fun _ _ _ => Subsingleton.elim _ _) (fun _ => h)

theorem Leaves.double (h : Leaves S a x) (hb : Holds S b) (ne : b ≠ 0) :
    2 ≤ exits S a := by
  let f : Fin 2 → G := fun i => if i = 0 then x else x+b
  have inj : Function.Injective f := by
    intro i j eq
    have neq : x ≠ x+b := fun h => ne (by simpa using (add_left_cancel
      (show x+b = x+0 by simpa using h.symm)))
    fin_cases i <;> fin_cases j <;> simp [f,neq,Ne.symm neq] at eq ⊢
  have each (i) : Leaves S a (f i) := by
    unfold f
    split
    · exact h
    · exact h.shift hb
  simpa using exits_lb f inj each

def weightA (r : ℕ) : ℝ := ((r:ℝ)-1)/r

def weightB (r : ℕ) : ℝ := 1/(r:ℝ)

def stripes (r : ℕ) (a b : G) : Arcs G := fun x y =>
  (if y = x+a then weightA r else 0) + (if y = x+b then weightB r else 0)

theorem weights (h : 2 ≤ r) :
    0 ≤ weightA r ∧ 0 ≤ weightB r ∧ weightA r + weightB r = 1 ∧
    1 ≤ 2*weightA r ∧ (r:ℝ)*weightB r = 1 := by
  have hr : (2:ℝ) ≤ r := by exact_mod_cast h
  have hp : (0:ℝ) < r := by linarith
  unfold weightA weightB
  refine ⟨div_nonneg (by linarith) hp.le,div_nonneg (by norm_num) hp.le,?_,?_,?_⟩
  · rw [← add_div,sub_add_cancel,div_self hp.ne']
  · rw [← mul_div_assoc,le_div_iff₀ hp]
    linarith
  · field_simp

theorem stripe_cut (r : ℕ) (a b : G) (S : Set G) :
    cut (stripes r a b) S = exits S a * weightA r + exits S b * weightB r := by
  unfold cut exits
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have row (g : G) (v : ℝ) :
      (∑ y : G, if x ∈ S ∧ y ∉ S then (if y = x+g then v else 0) else 0) =
        (if Leaves S g x then (1:ℝ) else 0)*v := by
    rw [Finset.sum_eq_single (x+g)]
    · by_cases q : Leaves S g x
      · rw [if_pos q,if_pos (show x ∈ S ∧ x+g ∉ S from q),if_pos rfl,one_mul]
      · rw [if_neg q,if_neg (show ¬(x ∈ S ∧ x+g ∉ S) from q),zero_mul]
    · intro y _ h
      simp [h]
    · simp
  have split_row (P : Prop) [Decidable P] (u v : ℝ) :
      (if P then u+v else 0) = (if P then u else 0)+(if P then v else 0) := by
    split <;> simp
  simp only [stripes,split_row,Finset.sum_add_distrib]
  rw [row,row]

theorem stripe_price (c : Metric G) (r : ℕ) (a b : G) :
    price c (stripes r a b) =
      (Nat.card G:ℝ)*(weightA r * c.w a + weightB r * c.w b) := by
  unfold price
  simp [stripes,add_mul,Finset.sum_add_distrib,ite_mul,Nat.card_eq_fintype_card,mul_add]

theorem stripes_feasible (hr : 2 ≤ r) (ha : a ≠ 0) (hb : b ≠ 0)
    (inj : Function.Injective (fun i : Fin r => (i:ℕ) • a))
    (gen : ∀ S : Set G, Holds S a → Holds S b → S.Nonempty → S = Set.univ) :
    Feasible (stripes r a b) := by
  obtain ⟨na,nb,total,major,minor⟩ := weights hr
  constructor
  · intro x y
    unfold stripes
    split <;> split <;> constructor <;> linarith
  · intro x
    simp [stripes,ha,hb]
  · intro x
    simpa [stripes,Finset.sum_add_distrib] using total
  · intro y
    have eq (x g : G) : y = x+g ↔ x = y-g := by
      rw [eq_comm,eq_sub_iff_add_eq]
    simpa [stripes,eq,Finset.sum_add_distrib] using total
  intro S hs ht
  rw [stripe_cut]
  by_cases ca : Holds S a
  · obtain ⟨x,hx⟩ := some_exit (show ¬ Holds S b from fun h => ht (gen S ca h hs))
    have cap : (r:ℝ) ≤ exits S b :=
      exits_lb (fun i : Fin r => x + (i:ℕ) • a)
        (fun _ _ e => inj (add_left_cancel e)) (fun i => hx.shift (ca.nsmul _))
    exact (le_of_eq minor.symm).trans
      ((mul_le_mul_of_nonneg_right cap nb).trans (le_add_of_nonneg_left
        (mul_nonneg (exits_nonneg S a) na)))
  obtain ⟨x,hx⟩ := some_exit ca
  by_cases cb : Holds S b
  · exact major.trans ((mul_le_mul_of_nonneg_right (hx.double cb hb) na).trans
      (le_add_of_nonneg_right (mul_nonneg (exits_nonneg S b) nb)))
  obtain ⟨y,hy⟩ := some_exit cb
  have h1 := mul_le_mul_of_nonneg_right hx.single na
  have h2 := mul_le_mul_of_nonneg_right hy.single nb
  linarith

def mirror (p : Arcs G) : Arcs G := fun x y => (p x y+p y x)/2

theorem mirror_price (c : Metric G) (sym : c.Symmetric) (p : Arcs G) :
    price c (mirror p) = price c p := by
  have eq : (∑ x, ∑ y, p y x*c.w (y-x)) = price c p := by
    rw [Finset.sum_comm]
    unfold price
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [← neg_sub y x,sym]
  unfold price at *
  simp only [mirror,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]
  rw [eq]
  ring

omit [AddCommGroup G] in
theorem mirror_cut (p : Arcs G) (S : Set G) :
    cut (mirror p) S = (cut p S + cut p Sᶜ)/2 := by
  unfold cut
  conv => rhs; lhs; rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [hx,hy,mirror]

omit [AddCommGroup G] [Fintype G] in
theorem complement_proper (hs : S.Nonempty) (ht : S ≠ Set.univ) :
    Sᶜ.Nonempty ∧ Sᶜ ≠ Set.univ := by
  constructor
  · by_contra he
    exact ht (Set.eq_univ_of_forall (fun x => by by_contra hx; exact he ⟨x,hx⟩))
  · intro he
    obtain ⟨x,hx⟩ := hs
    have hc : x ∈ Sᶜ := by rw [he]; trivial
    exact hc hx

omit [AddCommGroup G] in
theorem mirror_undirected (h : Feasible p) (cap : ∀ x y, 2*p x y ≤ 1) :
    Undirected (mirror p) := by
  have row (x : G) : ∑ y, mirror p x y = 1 := by
    simp [mirror,← Finset.sum_div,Finset.sum_add_distrib,h.incoming,h.outgoing]
  have sym (x y : G) : mirror p x y = mirror p y x := by simp [mirror,add_comm]
  refine ⟨⟨?_,?_,row,?_,?_⟩,sym,?_⟩
  · intro x y
    unfold mirror
    constructor <;> linarith [(h.range x y).1,(h.range y x).1,cap x y,cap y x]
  · intro x
    simp [mirror,h.loops]
  · intro y
    simpa only [fun x => sym x y] using row y
  · intro S hs ht
    have h1 := h.cuts S hs ht
    have h2 := h.cuts Sᶜ (complement_proper hs ht).1 (complement_proper hs ht).2
    rw [mirror_cut]
    linarith
  · intro x y
    unfold mirror
    linarith [cap x y,cap y x]


end FormalResearch.Discrete.AbelianTSP
