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
import CyclicReduction
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MiscYD.AddCombi.Kneser.Kneser

/-! The sum-free quotient witness follows by taking the stabilizer of C+C. -/

@[expose] public section
namespace LongWagner
open scoped Pointwise

/-- Kneser's aperiodic doubling inequality in a positive finite cyclic group. -/
def AperiodicDoubling : Prop :=
  ∀ (q : ℕ) [NeZero q] (I : Finset (ZMod q)), I.Nonempty →
    AddAction.stabilizer (ZMod q) (I+I) = ⊥ → 2*I.card ≤ (I+I).card+1

theorem quotient_witness_from_aperiodic (doubling : AperiodicDoubling) : CyclicQuotientWitness := by
  classical
  intro m _ C nonempty free
  let S := C+C
  let K := AddAction.stabilizer (ZMod m) S
  let Q := ZMod m ⧸ K
  let q := Nat.card Q
  have pos : 0 < q := Nat.card_pos
  let : NeZero q := ⟨pos.ne'⟩
  let proj : ZMod m →+ Q := QuotientAddGroup.mk' K
  have onto : Function.Surjective proj := QuotientAddGroup.mk'_surjective K
  let equiv : Q ≃+ ZMod q := (zmodAddCyclicAddEquiv (isAddCyclic_of_surjective proj onto)).symm
  let π : ZMod m →+ ZMod q := equiv.toAddMonoidHom.comp proj
  have surj : Function.Surjective π := equiv.surjective.comp onto
  have ker (z : ZMod m) : π z = 0 ↔ z ∈ K := by
    change equiv (proj z) = 0 ↔ z ∈ K
    rw [map_eq_zero_iff equiv equiv.injective]
    change z ∈ proj.ker ↔ z ∈ K
    rw [show proj.ker = K from QuotientAddGroup.ker_mk' K]
  let I := C.image π
  have pull (z : ZMod m) : π z ∈ I+I ↔ z ∈ S := by
    constructor
    · intro h
      obtain ⟨u, hu, v, hv, eq⟩ := Finset.mem_add.mp h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      have per : z-(a+b) ∈ K := (ker _).mp (by rw [map_sub, map_add, eq, sub_self])
      have translate := (AddAction.mem_stabilizer_finset.mp per (a+b)).mpr
        (Finset.add_mem_add ha hb)
      simpa only [vadd_eq_add, sub_add_cancel] using translate
    · intro h
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp h
      rw [map_add]
      exact Finset.add_mem_add (Finset.mem_image_of_mem π ha) (Finset.mem_image_of_mem π hb)
  have imgfree : ∀ u ∈ I, ∀ v ∈ I, u+v ∉ I := by
    intro u hu v hv huv
    obtain ⟨z, hz, eq⟩ := Finset.mem_image.mp huv
    have hit : z ∈ S := (pull z).mp (by rw [eq]; exact Finset.add_mem_add hu hv)
    obtain ⟨a, ha, b, hb, e⟩ := Finset.mem_add.mp hit
    exact free a ha b hb (e ▸ hz)
  have period : AddAction.stabilizer (ZMod q) (I+I) = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    obtain ⟨u, rfl⟩ := surj v
    apply (ker u).mpr
    apply AddAction.mem_stabilizer_finset.mpr
    intro z
    change u+z ∈ S ↔ z ∈ S
    rw [← pull, ← pull, map_add]
    exact AddAction.mem_stabilizer_finset.mp hv (π z)
  have kn := doubling q I (nonempty.image π) period
  have dis : Disjoint I (I+I) := Finset.disjoint_left.mpr (by
    intro x hx hsum
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hsum
    exact imgfree a ha b hb hx)
  have bound := Finset.card_le_univ (I ∪ (I+I))
  rw [Finset.card_union_of_disjoint dis, ZMod.card] at bound
  refine ⟨q, pos.ne', π, surj, imgfree, ?_⟩
  change 3*I.card ≤ q+1
  omega

/-- The proof of Kneser's theorem used here is the formalization of
Mantas Bakšys and Yaël Dillies included with this source. -/
theorem aperiodic_doubling : AperiodicDoubling := by
  intro q _ I ne period
  have hs := ne.add ne
  have stab : (I+I).addStab = 0 := by
    ext v
    change v ∈ (I+I).addStab ↔ v ∈ ({0} : Finset (ZMod q))
    rw [Finset.mem_addStab hs, Finset.mem_singleton]
    change v ∈ AddAction.stabilizer (ZMod q) (I+I) ↔ v = 0
    rw [period, AddSubgroup.mem_bot]
  simpa only [stab, add_zero, Finset.card_zero, two_mul] using Finset.add_kneser I I

/-- The global density bound, with the sumset theorem and every reduction discharged. -/
theorem cyclic_five_eighths : CyclicFiveEighths :=
  cyclic_from_quotient_witness (quotient_witness_from_aperiodic aperiodic_doubling)


end LongWagner
