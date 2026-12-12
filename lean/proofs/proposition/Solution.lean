import Target
import KneserBridge

theorem wishpool_solution : wishpool_target_prop := by
  intro m _ hnot A hfree
  have hcoprime : Nat.Coprime 3 m :=
    (Nat.prime_three.coprime_iff_not_dvd).2 hnot
  have hcube : LongWagner.ProjectiveCubeFree (A : Set (ZMod m)) := by
    intro x y z hsum
    exact hfree ⟨x, y, z, hsum⟩
  have hcard : 8 * A.card ≤ 5 * m :=
    LongWagner.cyclic_five_eighths m hcoprime A hcube
  have hreal : (8 : ℝ) * A.card ≤ 5 * (m : ℝ) := by
    exact_mod_cast hcard
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith
