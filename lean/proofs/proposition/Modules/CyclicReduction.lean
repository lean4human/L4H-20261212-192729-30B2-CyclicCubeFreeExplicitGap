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
import LongWagner

/-! The sparse-even branch using the inverse image of the selected evens. -/

@[expose] public section

namespace LongWagner

open Finset
open scoped BigOperators

private theorem four_within {X : Type*} [DecidableEq X] (S A B C D : Finset X)
    (sA : A ⊆ S) (sB : B ⊆ S) (sC : C ⊆ S) (sD : D ⊆ S)
    (a : 3*S.card < 4*A.card) (b : 3*S.card < 4*B.card)
    (c : 3*S.card < 4*C.card) (d : 3*S.card < 4*D.card) :
    ∃ x, x ∈ A ∧ x ∈ B ∧ x ∈ C ∧ x ∈ D := by
  by_contra empty
  have cover : S ⊆ (S \ A) ∪ (S \ B) ∪ (S \ C) ∪ (S \ D) := by
    intro x hs
    by_cases ha : x ∈ A
    · by_cases hb : x ∈ B
      · by_cases hc : x ∈ C
        · have hd : x ∉ D := fun hd => empty ⟨x, ha, hb, hc, hd⟩
          simp [hs, hd]
        · simp [hs, hc]
      · simp [hs, hb]
    · simp [hs, ha]
  have cap := Finset.card_le_card cover
  have ab := Finset.card_union_le (S \ A) (S \ B)
  have abc := Finset.card_union_le ((S \ A) ∪ (S \ B)) (S \ C)
  have abcd := Finset.card_union_le ((S \ A) ∪ (S \ B) ∪ (S \ C)) (S \ D)
  have qa := Finset.card_sdiff_add_card_eq_card sA
  have qb := Finset.card_sdiff_add_card_eq_card sB
  have qc := Finset.card_sdiff_add_card_eq_card sC
  have qd := Finset.card_sdiff_add_card_eq_card sD
  omega

/-- Change of variables between two finite classes with an arbitrary bijection. -/
private theorem filter_bijection {X : Type*} [DecidableEq X] (U V A : Finset X)
    (p : X → X) (hp : Function.Bijective p) (stable : ∀ x, p x ∈ V ↔ x ∈ U) :
    (U.filter (fun x => p x ∈ A)).card = (V.filter (fun x => x ∈ A)).card := by
  have eq : (U.filter (fun x => p x ∈ A)).image p = V.filter (fun x => x ∈ A) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hs, ha⟩, rfl⟩
      exact ⟨(stable x).2 hs, ha⟩
    · rintro ⟨hs, ha⟩
      obtain ⟨x, rfl⟩ := hp.surjective y
      exact ⟨x, ⟨(stable x).1 hs, ha⟩, rfl⟩
  rw [← eq]
  exact (Finset.card_image_of_injective _ hp.injective).symm

private theorem split_count {X : Type*} [DecidableEq X] [Fintype X]
    (S : Finset X) (P : X → Prop) [DecidablePred P] :
    (S.filter P).card + (Sᶜ.filter P).card = ((Finset.univ : Finset X).filter P).card := by
  let B := (Finset.univ : Finset X).filter P
  have eq₁ : S.filter P = B.filter (fun x => x ∈ S) := by ext x; simp [B, and_comm]
  have eq₂ : Sᶜ.filter P = B.filter (fun x => x ∉ S) := by ext x; simp [B, and_comm]
  rw [eq₁, eq₂]
  exact Finset.card_filter_add_card_filter_not (s := B) _

private theorem half_of_sum_free {G : Type*} [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (sub : T ⊆ S)
    (closed : ∀ a ∈ T, ∀ b ∈ T, a+b ∈ S)
    (free : ∀ a ∈ T, ∀ b ∈ T, a+b ∉ T) : 2*T.card ≤ S.card := by
  by_cases hT : T = ∅
  · simp [hT]
  obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hT
  let V := T.image (u + ·)
  have hV : V ⊆ S := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    exact closed u hu w hw
  have disj : Disjoint T V := Finset.disjoint_left.mpr (by
    intro v hv h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    exact free u hu w hw hv)
  have cap := Finset.card_le_card (Finset.union_subset sub hV)
  rw [Finset.card_union_of_disjoint disj] at cap
  have eq : V.card = T.card := Finset.card_image_of_injective _ (Equiv.addLeft u).injective
  omega

section Layers

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

private def doubles : Finset G := Finset.univ.image (fun x : G => x+x)

private theorem mem_doubles (x : G) : x ∈ (doubles : Finset G) ↔ ∃ u, u+u = x := by
  simp [doubles]

private theorem double_even (x : G) : x+x ∈ (doubles : Finset G) :=
  (mem_doubles _).2 ⟨x, rfl⟩

private theorem shift_doubles (u : G) (hu : u ∈ (doubles : Finset G)) (z : G) :
    z+u ∈ (doubles : Finset G) ↔ z ∈ (doubles : Finset G) := by
  let d : G →+ G := AddMonoidHom.id G + AddMonoidHom.id G
  have range_iff (t : G) : t ∈ (doubles : Finset G) ↔ t ∈ d.range := mem_doubles t
  rw [range_iff, range_iff]
  have mem := (range_iff u).mp hu
  constructor
  · intro h
    simpa using d.range.sub_mem h mem
  · intro h
    exact d.range.add_mem h mem

private theorem selected_evens_sum_free (A : Finset G) (hfree : ProjectiveCubeFree (A : Set G))
    (dense : 3*(doublesᶜ : Finset G).card < 4*((doublesᶜ : Finset G).filter (· ∈ A)).card)
    {u v : G} (eu : u ∈ (doubles : Finset G)) (ev : v ∈ (doubles : Finset G))
    (au : u ∈ A) (av : v ∈ A) : u+v ∉ A := by
  intro auv
  let O := (doublesᶜ : Finset G)
  let I (t : G) := O.filter (fun z => z+t ∈ A)
  have good (t : G) (et : t ∈ (doubles : Finset G)) : 3*O.card < 4*(I t).card := by
    have stable (z : G) : z+t ∈ O ↔ z ∈ O := by
      simpa only [O, Finset.mem_compl] using (shift_doubles t et z).not
    have eq := filter_bijection O O A (·+t) (Equiv.addRight t).bijective stable
    simpa only [I, eq] using dense
  have e₀ : (0 : G) ∈ doubles := (mem_doubles 0).2 ⟨0, by simp⟩
  have euv := (shift_doubles v ev u).2 eu
  obtain ⟨z, z₀, z₁, z₂, z₃⟩ := four_within O (I 0) (I u) (I v) (I (u+v))
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) (good 0 e₀) (good u eu) (good v ev) (good _ euv)
  have az : z ∈ A := by simpa using (Finset.mem_filter.mp z₀).2
  have auz : u+z ∈ A := by simpa only [add_comm z u] using (Finset.mem_filter.mp z₁).2
  have avz : v+z ∈ A := by simpa only [add_comm z v] using (Finset.mem_filter.mp z₂).2
  have auvz : u+v+z ∈ A := by simpa only [add_comm z (u+v)] using (Finset.mem_filter.mp z₃).2
  exact hfree u v z ⟨au, av, az, auv, auz, avz, auvz⟩

private theorem repeated_count (A : Finset G) (hfree : ProjectiveCubeFree (A : Set G))
    (htrip : Function.Bijective (fun z : G => z+z+z)) :
    2*((doublesᶜ : Finset G).filter (· ∈ A)).card +
    ((doublesᶜ : Finset G).filter (fun z => z+z ∈ A)).card ≤ 2*(doublesᶜ : Finset G).card := by
  let O := (doublesᶜ : Finset G)
  let f (z : G) : ℕ := if z ∈ A then 1 else 0
  have point (z : G) : f z + f (z+z) + f (z+z+z) ≤ 2 := by
    have ht (a : z ∈ A) (b : z+z ∈ A) := triple_absent hfree a b
    by_cases a : z ∈ A <;> by_cases b : z+z ∈ A <;> by_cases c : z+z+z ∈ A <;> simp_all [f]
  have sum := Finset.sum_le_sum (s := O) (fun z _ => point z)
  have stable (z : G) : z+z+z ∈ O ↔ z ∈ O := by
    simpa only [O, Finset.mem_compl, add_assoc] using (shift_doubles (z+z) (double_even z) z).not
  have eq := filter_bijection O O A (fun z => z+z+z) htrip stable
  simp only [f, Finset.sum_add_distrib, ← Finset.card_filter, Finset.sum_const,
    Nat.nsmul_eq_mul, eq] at sum
  change 2*(O.filter (· ∈ A)).card + (O.filter (fun z => z+z ∈ A)).card ≤ 2*O.card
  omega

end Layers

/-- A positive cyclic group has at most two roots of 2z=0. -/
theorem doubling_kernel_le_two (m : ℕ) [NeZero m] :
    ((Finset.univ : Finset (ZMod m)).filter (fun z => z+z = 0)).card ≤ 2 := by
  have sub : ((Finset.univ : Finset (ZMod m)).filter (fun z => z+z = 0)) ⊆
      {0, ((m/2 : ℕ) : ZMod m)} := by
    intro z hz
    have eq := (Finset.mem_filter.mp hz).2
    rcases (ZMod.neg_eq_self_iff z).mp (neg_eq_iff_add_eq_zero.mpr eq) with h | h
    · simp [h]
    · have val_eq : m/2 = z.val := by omega
      simp [val_eq]
  exact (Finset.card_le_card sub).trans Finset.card_le_two

/-- Everything in the sparse-even branch follows from projective cube-freeness.
The factor two is the size of the doubling kernel if doubling is nonbijective. -/
theorem sparse_even_data (m : ℕ) [NeZero m] (cop : Nat.Coprime 3 m) (A : Finset (ZMod m))
    (free : ProjectiveCubeFree (A : Set (ZMod m))) (dense : 5*m < 8*A.card)
    (low : 2*((Finset.univ : Finset (ZMod m)).filter (fun z => z+z ∈ A)).card ≤ m) :
    SparseEvenData m A := by
  let H := (doubles : Finset (ZMod m))
  let O := Hᶜ
  let k := ((Finset.univ : Finset (ZMod m)).filter (fun z => z+z = 0)).card
  let E := H.filter (· ∈ A)
  let V := O.filter (· ∈ A)
  let B := (Finset.univ : Finset (ZMod m)).filter (fun z => z+z ∈ A)
  let T := H.filter (fun z => z+z ∈ A)
  let R := O.filter (fun z => z+z ∈ A)
  have Kpos : 0 < k := Finset.card_pos.mpr ⟨0, by simp⟩
  have Ksmall : k ≤ 2 := doubling_kernel_le_two m
  have allH : m = H.card * k := by
    have h := doubling_uniform H (by
      intro y hy; obtain ⟨w, hw⟩ := (mem_doubles y).1 hy; exact ⟨w, hw.symm⟩)
    simpa [H, k, double_even] using h
  have countE : B.card = E.card * k := by
    have h := doubling_uniform E (by
      intro y hy; obtain ⟨w, hw⟩ := (mem_doubles y).1 (Finset.mem_filter.mp hy).1
      exact ⟨w, hw.symm⟩)
    simpa only [B, E, H, Finset.mem_filter, double_even, true_and] using h
  have selected : E.card + V.card = A.card := by simpa [E, V, O] using split_count H (· ∈ A)
  have halves : O.card + H.card = m := by simp [O, ZMod.card]
  have pre : T.card + R.card = B.card := split_count H (fun z => z+z ∈ A)
  change 2 * B.card ≤ m at low
  rcases (show k = 1 ∨ k = 2 by omega) with k₁ | k₂
  · left
    have all := allH
    simp only [k₁, Nat.mul_one] at all countE
    have empty : O.card = 0 := by omega
    have hV : V.card ≤ O.card := Finset.card_filter_le _ _
    change B.card = A.card
    omega
  · right
    simp only [k₂, Nat.mul_two] at allH countE
    have odd_dense : 3*O.card < 4*V.card := by omega
    have hT : 2*T.card ≤ H.card := by
      apply half_of_sum_free H T (Finset.filter_subset _ _)
      · intro u hu v hv
        exact (shift_doubles v (Finset.mem_filter.mp hv).1 u).2 (Finset.mem_filter.mp hu).1
      · intro u hu v hv huv
        have hsum := selected_evens_sum_free A free odd_dense (double_even u) (double_even v)
          (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
        have hpos : (u+v)+(u+v) ∈ A := (Finset.mem_filter.mp huv).2
        exact hsum (by simpa only [add_add_add_comm u v u v] using hpos)
    have hrep : 2*V.card + R.card ≤ 2*O.card := repeated_count A free (tripling_bijective m cop)
    exact ⟨H.card, V.card, E.card, R.card, T.card, by omega, by omega, by omega, by omega, hT⟩

/-- The only remaining hypothesis is the dense-even six-step exclusion.
It is explicitly quantified, so this is a conditional reduction of the full theorem. -/
theorem cyclic_from_six_exclusion
    (six : ∀ (m : ℕ) [NeZero m], Nat.Coprime 3 m → ∀ A : Finset (ZMod m),
      ProjectiveCubeFree (A : Set (ZMod m)) → 5*m < 8*A.card →
      m < 2*((Finset.univ : Finset (ZMod m)).filter (fun z => z+z ∈ A)).card →
      ∀ x ∈ A, x+x ∈ A → (x+x+x)+(x+x+x) ∉ A) : CyclicFiveEighths :=
  cyclic_from_closing_data six sparse_even_data

/-- A residue class of an additive homomorphism to the order-five quotient. -/
def classFive {G : Type*} [AddCommGroup G] [Fintype G] (π : G →+ ZMod 5) (r : ZMod 5) : Finset G :=
  Finset.univ.filter (fun z => π z = r)

/-- The group-structure input. A sum-free set of density greater than 3/8
either avoids all doubles or fills more than 7/8 of each of two order-five
classes. Surjectivity and containment in their union are unnecessary here. -/
def LargeSumFreeStructure : Prop :=
  ∀ (m : ℕ) [NeZero m] (C : Finset (ZMod m)),
    (∀ u ∈ C, ∀ v ∈ C, u+v ∉ C) → 3*m < 8*C.card →
    (∀ z : ZMod m, z+z ∉ C) ∨
    ∃ (π : ZMod m →+ ZMod 5) (a b : ZMod 5), a ≠ b ∧
      7*(classFive π a).card < 8*((classFive π a).filter (· ∈ C)).card ∧
      7*(classFive π b).card < 8*((classFive π b).filter (· ∈ C)).card

private theorem six_double {G : Type*} [AddCommGroup G] (x : G) :
    (6 : ℕ) • x = (x+x+x)+(x+x+x) := by
  have h₃ : (3 : ℕ) • x = x+x+x := by
    rw [show (3 : ℕ) = 2+1 by rfl, add_nsmul, two_nsmul, one_nsmul]
  rw [show (6 : ℕ) = 3+3 by rfl, add_nsmul, h₃]

private theorem six_mod_five : ∀ s : ZMod 5, (6 : ℕ) • s = s := by decide

private theorem large_even_meets_shift {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A : Finset G) (u : G)
    (high : Fintype.card G < 2*((Finset.univ : Finset G).filter (fun z => z+z ∈ A)).card) :
    ∃ z : G, z+z ∈ A ∧ (z+z)+(u+u) ∈ A := by
  let B := (Finset.univ : Finset G).filter (fun z => z+z ∈ A)
  let V := (Finset.univ : Finset G).filter (fun z => z+u ∈ B)
  have same : V.card = B.card := by
    simpa [V] using filter_bijection (Finset.univ : Finset G) Finset.univ B (·+u)
      (Equiv.addRight u).bijective (by simp)
  change Fintype.card G < 2*B.card at high
  have bound : (Finset.univ : Finset G).card < B.card + V.card := by
    rw [Finset.card_univ]; omega
  obtain ⟨z, hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card B.subset_univ V.subset_univ bound
  have hzB := (Finset.mem_inter.mp hz).1
  have hzV := (Finset.mem_inter.mp hz).2
  have hz₂ : (z+u)+(z+u) ∈ A := (Finset.mem_filter.mp (Finset.mem_filter.mp hzV).2).2
  exact ⟨z, (Finset.mem_filter.mp hzB).2, by simpa only [add_add_add_comm z u z u] using hz₂⟩

private theorem two_dense_classes_impossible {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (A C : Finset G) (free : ProjectiveCubeFree (A : Set G)) (x : G) (hx : x ∈ A) (hxx : x+x ∈ A)
    (sub : ∀ z ∈ C, z ∈ A ∧ z + 6 • x ∈ A) (π : G →+ ZMod 5) (a b : ZMod 5) (ab : a ≠ b)
    (da : 7*(classFive π a).card < 8*((classFive π a).filter (· ∈ C)).card)
    (db : 7*(classFive π b).card < 8*((classFive π b).filter (· ∈ C)).card) : False := by
  let F := classFive π
  let D (r : ZMod 5) := 7*(F r).card < 8*((F r).filter (· ∈ A)).card
  let s := π x
  let t := (6 : ℕ) • x
  have hshift : π t = s := by rw [show π t = (6 : ℕ) • π x from map_nsmul π 6 x, six_mod_five]
  have stable (r : ZMod 5) (w z : G) : z+w ∈ F (r + π w) ↔ z ∈ F r := by
    simp [F, classFive, map_add]
  have starts (r : ZMod 5) (w : G) : ((F r).filter (fun z => z+w ∈ A)).card =
      ((F (r+π w)).filter (· ∈ A)).card :=
    filter_bijection (F r) (F (r+π w)) A (·+w) (Equiv.addRight w).bijective (stable r w)
  have sizes (r : ZMod 5) (w : G) : (F r).card = (F (r+π w)).card := by
    simpa using filter_bijection (F r) (F (r+π w)) Finset.univ (·+w)
      (Equiv.addRight w).bijective (stable r w)
  have both (r : ZMod 5) (h : 7*(F r).card < 8*((F r).filter (· ∈ C)).card) : D r ∧ D (r+s) := by
    have direct : (F r).filter (· ∈ C) ⊆ (F r).filter (· ∈ A) := by
      intro z hz; obtain ⟨fr, cz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨fr, (sub z cz).1⟩
    have moved : (F r).filter (· ∈ C) ⊆ (F r).filter (fun z => z+t ∈ A) := by
      intro z hz; obtain ⟨fr, cz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨fr, (sub z cz).2⟩
    have direct_count := Finset.card_le_card direct
    have moved_count := Finset.card_le_card moved
    have cap := sizes r t
    rw [starts r t, hshift] at moved_count
    rw [hshift] at cap
    change 7*(F r).card < 8*((F r).filter (· ∈ A)).card ∧
      7*(F (r+s)).card < 8*((F (r+s)).filter (· ∈ A)).card
    omega
  obtain ⟨ga, gas⟩ := both a da
  obtain ⟨gb, gbs⟩ := both b db
  have support (v : ZMod 5) (hv : v=a ∨ v=b ∨ v=a+s ∨ v=b+s) : D v := by
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have cycle : ∃ r : ZMod 5,
      (r = a ∨ r = b ∨ r = a+s ∨ r = b+s) ∧
      (r+s = a ∨ r+s = b ∨ r+s = a+s ∨ r+s = b+s) ∧
      (r+s+s = a ∨ r+s+s = b ∨ r+s+s = a+s ∨ r+s+s = b+s) := five_classes a b s ab
  obtain ⟨r, cr, cr₁, cr₂⟩ := cycle
  let W (w : G) := (F r).filter (fun z => z+w ∈ A)
  have large (w : G) (good : D (r+π w)) : 3*(F r).card < 4*(W w).card := by
    change 7*(F (r+π w)).card < 8*((F (r+π w)).filter (· ∈ A)).card at good
    change 3*(F r).card < 4*((F r).filter (fun z => z+w ∈ A)).card
    rw [starts, sizes r w]; omega
  have d₀ := large 0 (by simpa using support _ cr)
  have d₁ := large x (support _ cr₁)
  have d₂ := large (x+x) (by simpa only [map_add, add_assoc, s] using support _ cr₂)
  obtain ⟨z, h₀, h₁, h₂, _⟩ := four_within (F r) (W 0) (W x) (W (x+x)) (W 0)
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) d₀ d₁ d₂ d₀
  exact no_three_consecutive free hx hxx z ⟨by simpa using (Finset.mem_filter.mp h₀).2,
    (Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩

/-- The cyclic all-orders statement follows from the large sum-free structure
lemma alone. Both the transition to six-step absence and the sparse-even branch
are proved in this file. -/
theorem cyclic_from_sum_free_structure (structure_input : LargeSumFreeStructure) : CyclicFiveEighths := by
  apply cyclic_from_six_exclusion
  intro m _ _ A free size even x hx hxx h₆
  let C := (Finset.univ : Finset (ZMod m)).filter (fun z => z ∈ A ∧ z + 6 • x ∈ A)
  have mem (z : ZMod m) : z ∈ C ↔ z ∈ A ∧ z + 6 • x ∈ A := by simp [C]
  have selected : 6 • x ∈ A := by simpa only [six_double] using h₆
  have sumfree (u : ZMod m) (hu : u ∈ C) (v : ZMod m) (hv : v ∈ C) : u+v ∉ C := by
    intro huv
    exact translated_intersection_sum_free free selected ((mem u).1 hu) ((mem v).1 hv) ((mem _).1 huv)
  have seven := seven_translate_average A free x hx hxx
  change 7*A.card ≤ 4*Fintype.card (ZMod m)+C.card at seven
  rw [ZMod.card] at seven
  have dense : 3*m < 8*C.card := by omega
  rcases structure_input m C sumfree dense with no_even | ⟨π, a, b, ab, da, db⟩
  · have high : Fintype.card (ZMod m) <
        2*((Finset.univ : Finset (ZMod m)).filter (fun z => z+z ∈ A)).card := by
      simpa only [ZMod.card] using even
    obtain ⟨z, hz, hz₆⟩ := large_even_meets_shift A (x+x+x) high
    exact no_even z ((mem _).2 ⟨hz, by simpa only [six_double] using hz₆⟩)
  · exact two_dense_classes_impossible A C free x hx hxx (fun z hz => (mem z).1 hz) π a b ab da db

/-- Kneser's quotient consequence before the density and small-index arguments:
the image I of a nonempty sum-free C in some cyclic quotient is sum-free and
satisfies 3|I| ≤ q+1, where q is the order of the quotient. -/
def CyclicQuotientWitness : Prop :=
  ∀ (m : ℕ) [NeZero m] (C : Finset (ZMod m)), C.Nonempty →
    (∀ u ∈ C, ∀ v ∈ C, u+v ∉ C) →
    ∃ q : ℕ, q ≠ 0 ∧ ∃ π : ZMod m →+ ZMod q, Function.Surjective π ∧
      (∀ u ∈ C.image π, ∀ v ∈ C.image π, u+v ∉ C.image π) ∧ 3*(C.image π).card ≤ q+1

/-- The integer classification and the two class alternatives follow from the
cyclic quotient witness. Both arithmetic thresholds and the lift back to the
original group are included. -/
theorem structure_from_quotient_witness (quot : CyclicQuotientWitness) : LargeSumFreeStructure := by
  intro m _ C free dense
  obtain ⟨q, hq, π, surj, sf, small⟩ := quot m C (Finset.card_pos.mp (by omega)) free
  let : NeZero q := ⟨hq⟩
  let k := ((Finset.univ : Finset (ZMod m)).filter (fun z => π z = 0)).card
  have counts (D : Finset (ZMod q)) :
      ((Finset.univ : Finset (ZMod m)).filter (fun z => π z ∈ D)).card = D.card*k := by
    apply count_equal_fibres
    intro y _
    obtain ⟨u, rfl⟩ := surj y
    exact fibre_card_at_image π u
  have total : m = q*k := by simpa [ZMod.card] using counts Finset.univ
  have sub : C ⊆ (Finset.univ : Finset (ZMod m)).filter (fun z => π z ∈ C.image π) := by
    intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem π hx⟩
  have cap := Finset.card_le_card sub
  rw [counts] at cap
  have lower : 3*q < 8*(C.image π).card := by
    by_contra! bad
    have mul := Nat.mul_le_mul_right k bad
    rw [Nat.mul_assoc, Nat.mul_assoc, ← total] at mul
    omega
  rcases index_classification q (C.image π).card small lower with ⟨rfl, _⟩ | ⟨rfl, two⟩
  · left
    intro z hz
    have in_image := Finset.mem_image_of_mem π hz
    have mod_two : ∀ j : ZMod 2, j+j=0 := by decide
    have i0 : (0 : ZMod 2) ∈ C.image π := by simpa only [map_add, mod_two] using in_image
    exact sf 0 i0 0 i0 (by simpa using i0)
  · right
    obtain ⟨a, b, ne, classes⟩ := Finset.card_eq_two.mp two
    let U := (classFive π a).filter (· ∈ C)
    let V := (classFive π b).filter (· ∈ C)
    have class_size (r : ZMod 5) : (classFive π r).card = k := by
      obtain ⟨w, rfl⟩ := surj r
      exact fibre_card_at_image π w
    have sizeU : U.card ≤ k := (Finset.card_filter_le _ _).trans_eq (class_size a)
    have sizeV : V.card ≤ k := (Finset.card_filter_le _ _).trans_eq (class_size b)
    have belongs (x : ZMod m) (hx : x ∈ C) : π x = a ∨ π x = b := by
      simpa only [classes, Finset.mem_insert, Finset.mem_singleton] using Finset.mem_image_of_mem π hx
    have disj : Disjoint U V := Finset.disjoint_left.mpr (by
      intro x xu xv
      have ea : π x = a := (Finset.mem_filter.mp (Finset.mem_filter.mp xu).1).2
      have eb : π x = b := (Finset.mem_filter.mp (Finset.mem_filter.mp xv).1).2
      exact ne (ea.symm.trans eb))
    have cov : U ∪ V = C := by
      ext x
      constructor
      · intro h
        rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_filter.mp h).2
      · intro h
        rcases belongs x h with e | e
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨by simp [classFive, e], h⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨by simp [classFive, e], h⟩))
    have split : C.card = U.card+V.card := by rw [← cov, Finset.card_union_of_disjoint disj]
    have mass : 3*(5*k) < 8*(U.card+V.card) := by simpa only [total, split] using dense
    obtain ⟨ha,hb⟩ := index_five_density k U.card V.card sizeU sizeV mass
    exact ⟨π, a, b, ne, by simpa only [class_size] using ha, by simpa only [class_size] using hb⟩

theorem cyclic_from_quotient_witness (quot : CyclicQuotientWitness) : CyclicFiveEighths :=
  cyclic_from_sum_free_structure (structure_from_quotient_witness quot)

end LongWagner
