/-
MIT License

Copyright (c) 2026 Sisyphus-usiy

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted by Codex for the pinned Lean version and proof checker.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic

/-! Finite algebra and counting lemmas for the projective-cube argument. -/

@[expose] public section

namespace LongWagner

open Finset
open scoped BigOperators

/-- Consecutive triples starting at 0, 3, 1 and 4 bound the two overlapping
six-position windows. Only the two endpoint values need binary bounds here. -/
theorem seven_positions (a b c d e f g : ℕ) (ha : a ≤ 1) (hg : g ≤ 1)
    (h₀ : a + b + c ≤ 2) (h₃ : d + e + f ≤ 2)
    (h₁ : b + c + d ≤ 2) (h₄ : e + f + g ≤ 2) :
    a + b + c + d + e + f + g ≤ 4 + a * g := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;>
    omega

/-- The two integer inequalities obtained after applying Kneser to the
stabilizer quotient leave two possible indices and support sizes. -/
theorem index_classification (q k : ℕ) (hK : 3 * k ≤ q + 1) (hD : 3 * q < 8 * k) :
    (q = 2 ∧ k = 1) ∨ (q = 5 ∧ k = 2) := by
  omega

/-- If two classes of size s cover more than 3/8 of five classes, each of the
two is occupied on more than 7/8 of its points. -/
theorem index_five_density (s a b : ℕ) (ha : a ≤ s) (hb : b ≤ s)
    (h : 3 * (5 * s) < 8 * (a + b)) : 7*s < 8*a ∧ 7*s < 8*b := by omega

/-- Three classes of density greater than 7/8 contradict the averaged
three-position inequality on a class of cardinality s. -/
theorem dense_three_classes (s a b c : ℕ) (ha : 7*s < 8*a) (hb : 7*s < 8*b)
    (hc : 7*s < 8*c) : 2*s < a+b+c := by omega

/-- The union of two support classes and their translates in the order-five
quotient always covers a complete three-position window, including step zero. -/
theorem five_classes : ∀ a b s : Fin 5, a ≠ b → ∃ z : Fin 5,
    (z = a ∨ z = b ∨ z = a + s ∨ z = b + s) ∧
    (z+s = a ∨ z+s = b ∨ z+s = a+s ∨ z+s = b+s) ∧
    (z+s+s = a ∨ z+s+s = b ∨ z+s+s = a+s ∨ z+s+s = b+s) := by
  decide

/-- All seven subset sums must be considered, even when their values repeat. -/
def ProjectiveCubeFree {G : Type*} [Add G] (A : Set G) : Prop :=
  ∀ x y z : G, ¬ (x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x + y ∈ A ∧
    x + z ∈ A ∧ y + z ∈ A ∧ x + y + z ∈ A)

/-- The density bound at a fixed positive order. -/
def ProjectiveDensityBound (m : ℕ) [NeZero m] : Prop :=
  ∀ A : Finset (ZMod m), ProjectiveCubeFree (A : Set (ZMod m)) → 8 * A.card ≤ 5 * m

/-- The all-orders cyclic assertion including its coprimality hypothesis. -/
def CyclicFiveEighths : Prop :=
  ∀ (m : ℕ) [NeZero m], Nat.Coprime 3 m → ProjectiveDensityBound m

section Group

variable {G : Type*} [AddCommGroup G] {A : Set G}

theorem triple_absent (h : ProjectiveCubeFree A) {x : G} (hx : x ∈ A)
    (hxx : x + x ∈ A) : x + x + x ∉ A :=
  fun hxxx => h x x x ⟨hx, hx, hx, hxx, hxx, hxx, hxxx⟩

theorem no_three_consecutive (h : ProjectiveCubeFree A) {x : G} (hx : x ∈ A)
    (hxx : x + x ∈ A) (z : G) : ¬ (z ∈ A ∧ z+x ∈ A ∧ z+(x+x) ∈ A) := by
  rintro ⟨hz, hz₁, hz₂⟩
  have hxz : x + z ∈ A := by simpa only [add_comm z x] using hz₁
  have hxxz : x+x+z ∈ A := by simpa only [add_comm z (x+x)] using hz₂
  exact h x x z ⟨hx, hx, hz, hxx, hxz, hxz, hxxz⟩

/-- If t is selected, two members of its intersection cannot have their sum
in the same intersection. Here a member u satisfies u ∈ A and u+t ∈ A. -/
theorem translated_intersection_sum_free (h : ProjectiveCubeFree A) {t : G}
    (ht : t ∈ A) {u v : G} (hu : u ∈ A ∧ u+t ∈ A) (hv : v ∈ A ∧ v+t ∈ A) :
    ¬ (u+v ∈ A ∧ u+v+t ∈ A) :=
  fun huv => h u v t ⟨hu.1, hv.1, ht, huv.1, hu.2, hv.2, huv.2⟩

end Group

section WindowAverage

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

private def mark (A : Finset G) (z : G) : ℕ := if z ∈ A then 1 else 0

omit [AddCommGroup G] in
private theorem mark_sum (A : Finset G) : ∑ z : G, mark A z = A.card := by simp [mark]

private theorem binary_three {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    (h : ¬ (P ∧ Q ∧ R)) :
    (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) ≤ (2 : ℕ) := by
  by_cases a : P <;> by_cases b : Q <;> by_cases c : R <;> simp_all

/-- The seven-position bound after summing over all starts in a finite abelian
group. The filtered cardinality counts precisely A intersected with A minus 6x. -/
theorem seven_translate_average (A : Finset G) (h : ProjectiveCubeFree (A : Set G))
    (x : G) (hx : x ∈ A) (hxx : x+x ∈ A) :
    7 * A.card ≤ 4 * Fintype.card G +
      ((Finset.univ : Finset G).filter (fun z => z ∈ A ∧ z + 6 • x ∈ A)).card := by
  let w (z : G) (k : ℕ) := mark A (z + k • x)
  have hb (z : G) (k : ℕ) : w z k ≤ 1 := by simp [w, mark]; split <;> decide
  have triple (z : G) (k : ℕ) : w z k + w z (k+1) + w z (k+2) ≤ 2 := by
    have hn := no_three_consecutive h hx hxx (z + k • x)
    change ¬ ((z+k • x) ∈ A ∧ (z+k • x)+x ∈ A ∧ (z+k • x)+(x+x) ∈ A) at hn
    simpa [w, mark, add_nsmul, two_nsmul, add_assoc] using (binary_three hn)
  have window (z : G) : w z 0 + w z 1 + w z 2 + w z 3 + w z 4 + w z 5 + w z 6 ≤
      4 + w z 0 * w z 6 :=
    seven_positions _ _ _ _ _ _ _ (hb z 0) (hb z 6) (triple z 0) (triple z 3)
      (triple z 1) (triple z 4)
  have translated (k : ℕ) : (∑ z : G, w z k) = A.card := by
    calc
      _ = ∑ z : G, mark A z := (Equiv.addRight (k • x)).bijective.sum_comp (mark A)
      _ = _ := mark_sum A
  have ends : (∑ z : G, w z 0 * w z 6) =
      ((Finset.univ : Finset G).filter (fun z => z ∈ A ∧ z + 6 • x ∈ A)).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases l : z ∈ A <;> by_cases r : z + 6 • x ∈ A <;> simp [w, mark, l, r]
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset G)) (fun z _ => window z)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul,
    translated, ends] at total
  omega

end WindowAverage

section Counting

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Given a finite population B and its inverse image C under a map, the
overlap and the double holes satisfy the unsigned inclusion-exclusion identity. -/
theorem double_hole_count (B C : Finset X) :
    (B ∩ C).card + Fintype.card X = B.card + C.card + (Bᶜ ∩ Cᶜ).card := by
  have hunion := Finset.card_union_add_card_inter B C
  have hcompl := Finset.card_compl_add_card (B ∪ C)
  rw [Finset.compl_union] at hcompl
  omega

/-- An injection from double hits into double holes implies that the number of
first-coordinate hits plus the number of second-coordinate hits is at most |X|. -/
theorem double_hole_bound (B C : Finset X) (p : X → X) (hinj : Function.Injective p)
    (holes : ∀ x ∈ B ∩ C, p x ∈ Bᶜ ∩ Cᶜ) : B.card + C.card ≤ Fintype.card X := by
  have hcard : (B ∩ C).card ≤ (Bᶜ ∩ Cᶜ).card :=
    Finset.card_le_card_of_injOn p holes hinj.injOn
  have hcount := double_hole_count B C
  omega

/-- The strict thresholds 5/8 and 1/2 contradict the double-hole bound. -/
theorem dense_double_hole_impossible (B C : Finset X) (p : X → X)
    (hinj : Function.Injective p) (holes : ∀ x ∈ B ∩ C, p x ∈ Bᶜ ∩ Cᶜ)
    (hd : 5 * Fintype.card X < 8 * B.card) (hb : Fintype.card X < 2 * C.card) : False := by
  have h := double_hole_bound B C p hinj holes
  omega

/-- Four sets of density greater than 3/4 have a common point. This is the
starting-point argument in the high odd-density branch. -/
theorem four_dense_intersect (A B C D : Finset X)
    (hA : 3 * Fintype.card X < 4 * A.card) (hB : 3 * Fintype.card X < 4 * B.card)
    (hC : 3 * Fintype.card X < 4 * C.card) (hD : 3 * Fintype.card X < 4 * D.card) :
    ∃ x, x ∈ A ∧ x ∈ B ∧ x ∈ C ∧ x ∈ D := by
  by_contra empty
  have cover : (Finset.univ : Finset X) ⊆ Aᶜ ∪ Bᶜ ∪ Cᶜ ∪ Dᶜ := by
    intro x _
    by_cases a : x ∈ A
    · by_cases b : x ∈ B
      · by_cases c : x ∈ C
        · have d : x ∉ D := fun d => empty ⟨x, a, b, c, d⟩
          simp [d]
        · simp [c]
      · simp [b]
    · simp [a]
  have all := Finset.card_le_card cover
  rw [Finset.card_univ] at all
  have u₁ := Finset.card_union_le Aᶜ Bᶜ
  have u₂ := Finset.card_union_le (Aᶜ ∪ Bᶜ) Cᶜ
  have u₃ := Finset.card_union_le (Aᶜ ∪ Bᶜ ∪ Cᶜ) Dᶜ
  have a := Finset.card_compl_add_card A
  have b := Finset.card_compl_add_card B
  have c := Finset.card_compl_add_card C
  have d := Finset.card_compl_add_card D
  omega

omit [DecidableEq X] in
/-- Counting by equal-size fibres, applicable to the doubling map onto 2G. -/
theorem count_equal_fibres {Y : Type*} [DecidableEq Y] (d : X → Y) (B : Finset Y) (s : ℕ)
    (fibres : ∀ y ∈ B, ((Finset.univ : Finset X).filter (fun x => d x = y)).card = s) :
    ((Finset.univ : Finset X).filter (fun x => d x ∈ B)).card = B.card * s := by
  rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ B d]
  exact Finset.sum_const_nat fibres

end Counting

/-- Equal fibres on the image, with an explicit translation bijection. -/
theorem fibre_card_at_image {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G]
    [DecidableEq H] [DecidableEq G] (d : G →+ H) (u : G) :
    ((Finset.univ : Finset G).filter (fun z => d z = d u)).card =
      ((Finset.univ : Finset G).filter (fun z => d z = 0)).card := by
  have image_eq : (((Finset.univ : Finset G).filter (fun z => d z = 0)).image (· + u)) =
      Finset.univ.filter (fun z => d z = d u) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp [map_add, hz]
    · intro hy
      exact ⟨y-u, by simp [map_sub, hy], sub_add_cancel y u⟩
  rw [← image_eq]
  exact Finset.card_image_of_injective _ (Equiv.addRight u).injective

/-- Uniformity of doubling onto its image as an equality of integer cardinalities. -/
theorem doubling_uniform {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (B : Finset G) (in_image : ∀ y ∈ B, ∃ u, y = u+u) :
    ((Finset.univ : Finset G).filter (fun x => x+x ∈ B)).card = B.card *
      ((Finset.univ : Finset G).filter (fun x => x+x = 0)).card := by
  apply count_equal_fibres (fun x : G => x+x) B
  intro y hy
  obtain ⟨u, rfl⟩ := in_image y hy
  exact fibre_card_at_image (AddMonoidHom.id G + AddMonoidHom.id G) u

/-- Coprimality makes tripling a bijection even when the cyclic order is composite. -/
theorem tripling_bijective (m : ℕ) (h : Nat.Coprime 3 m) :
    Function.Bijective (fun z : ZMod m => z+z+z) := by
  have hunit := (ZMod.unitOfCoprime 3 h).mulLeft_bijective
  have triple (z : ZMod m) : (3 : ZMod m) * z = z+z+z := by
    calc
      _ = (3 : ℕ) • z := (nsmul_eq_mul 3 z).symm
      _ = _ := by rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
  simpa only [ZMod.coe_unitOfCoprime, Nat.cast_ofNat, triple] using hunit

/-- The dense-even branch once the sum-free structure argument has excluded
6x. The inverse image under doubling measures density inside the even subgroup. -/
theorem dense_even_contradiction (m : ℕ) [NeZero m] (hcop : Nat.Coprime 3 m)
    (A : Finset (ZMod m)) (hfree : ProjectiveCubeFree (A : Set (ZMod m)))
    (h₆ : ∀ x ∈ A, x+x ∈ A → (x+x+x)+(x+x+x) ∉ A)
    (hdense : 5*m < 8*A.card)
    (heven : m < 2*((Finset.univ : Finset (ZMod m)).filter (fun x => x+x ∈ A)).card) : False := by
  let B := (Finset.univ : Finset (ZMod m)).filter (fun x => x+x ∈ A)
  apply dense_double_hole_impossible A B (fun x => x+x+x) (tripling_bijective m hcop).injective
  · intro x hx
    obtain ⟨hx₁, hxB⟩ := Finset.mem_inter.mp hx
    have hx₂ : x+x ∈ A := (Finset.mem_filter.mp hxB).2
    refine Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr (triple_absent hfree hx₁ hx₂), ?_⟩
    exact Finset.mem_compl.mpr (fun hb => h₆ x hx₁ hx₂ (Finset.mem_filter.mp hb).2)
  · simpa only [ZMod.card] using hdense
  · simpa only [ZMod.card, B] using heven

/-- Integer form of the final density estimate for m=4t. -/
theorem even_multiple_of_four_bound (t odds two fours : ℕ)
    (hrepeated : odds + two ≤ 2*t) (hsumfree : 2*fours ≤ t) :
    8*(odds+two+fours) ≤ 5*(4*t) := by omega

/-- Integer form of the final density estimate for m=2t with t odd. -/
theorem twice_odd_bound (t odds evens : ℕ)
    (hrepeated : 2*odds + evens ≤ 2*t) (heven : 2*evens ≤ t) :
    8*(odds+evens) ≤ 5*(2*t) := by omega

/-- The two alternatives for the sparse-even branch. The second alternative
counts selected odds O, selected evens E and the odd/even preimages R,T of
selected even residues, with M the cardinality of the even subgroup. -/
def SparseEvenData (m : ℕ) [NeZero m] (A : Finset (ZMod m)) : Prop :=
  ((Finset.univ : Finset (ZMod m)).filter (fun z => z+z ∈ A)).card = A.card ∨
  ∃ M O E R T : ℕ, m = 2*M ∧ A.card = O+E ∧ R+T = 2*E ∧ 2*O+R ≤ 2*M ∧ 2*T ≤ M

/-- All-orders reduction to the six-step exclusion and explicit coset counts.
Both antecedents are propositions. -/
theorem cyclic_from_closing_data
    (six : ∀ (m : ℕ) [NeZero m], Nat.Coprime 3 m → ∀ A : Finset (ZMod m),
      ProjectiveCubeFree (A : Set (ZMod m)) → 5*m < 8*A.card →
      m < 2*((Finset.univ : Finset (ZMod m)).filter (fun z => z+z ∈ A)).card →
      ∀ x ∈ A, x+x ∈ A → (x+x+x)+(x+x+x) ∉ A)
    (layers : ∀ (m : ℕ) [NeZero m], Nat.Coprime 3 m → ∀ A : Finset (ZMod m),
      ProjectiveCubeFree (A : Set (ZMod m)) → 5*m < 8*A.card →
      2*((Finset.univ : Finset (ZMod m)).filter (fun z => z+z ∈ A)).card ≤ m →
      SparseEvenData m A) : CyclicFiveEighths := by
  intro m _ hcop A hfree
  by_contra! hsize
  by_cases heven : m < 2*((Finset.univ : Finset (ZMod m)).filter (fun z => z+z ∈ A)).card
  · exact dense_even_contradiction m hcop A hfree (six m hcop A hfree hsize heven) hsize heven
  · rcases layers m hcop A hfree hsize (Nat.le_of_not_gt heven) with h | ⟨M, O, E, R, T, h⟩
    · omega
    · obtain ⟨hm, ha, hpre, hrepeated, hsumfree⟩ := h
      omega

end LongWagner
