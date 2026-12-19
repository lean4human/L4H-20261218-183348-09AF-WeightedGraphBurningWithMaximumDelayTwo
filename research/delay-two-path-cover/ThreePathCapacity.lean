import WalkCapacity

namespace YuWeightedBurning

def delayTwoWidth (j : ℕ) : ℕ := 2 * (j / 2) + 1

/-- Exact totals produced by assigning each available slot to one of three paths. -/
inductive ThreePathSlots : ℕ → ℕ → ℕ → ℕ → Prop
  | zero : ThreePathSlots 0 0 0 0
  | left {k a b c : ℕ} (slots : ThreePathSlots k a b c) :
      ThreePathSlots (k + 1) (a + delayTwoWidth k) b c
  | middle {k a b c : ℕ} (slots : ThreePathSlots k a b c) :
      ThreePathSlots (k + 1) a (b + delayTwoWidth k) c
  | right {k a b c : ℕ} (slots : ThreePathSlots k a b c) :
      ThreePathSlots (k + 1) a b (c + delayTwoWidth k)

def ThreePathFits (k a b c : ℕ) : Prop :=
  ∃ x y z, ThreePathSlots k x y z ∧ a ≤ x ∧ b ≤ y ∧ c ≤ z

private def totals : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(0, 0, 0)]
  | k + 1 =>
    (totals k).flatMap fun (a, b, c) =>
      [(a + delayTwoWidth k, b, c), (a, b + delayTwoWidth k, c), (a, b, c + delayTwoWidth k)]

private theorem slots_of_mem_totals {k a b c : ℕ}
    (h : (a, b, c) ∈ totals k) : ThreePathSlots k a b c := by
  induction k generalizing a b c with
  | zero =>
    simp [totals] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact .zero
  | succ k ih =>
    obtain ⟨⟨x, y, z⟩, member, next⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at next
    have prior := ih member
    rcases next with equal | equal | equal
    · injection equal with ha hbc
      injection hbc with hb hc
      subst a b c
      exact .left prior
    · injection equal with ha hbc
      injection hbc with hb hc
      subst a b c
      exact .middle prior
    · injection equal with ha hbc
      injection hbc with hb hc
      subst a b c
      exact .right prior

private def fits (k a b c : ℕ) : Bool :=
  (totals k).any fun (x, y, z) => a ≤ x && b ≤ y && c ≤ z

private theorem fits_sound {k a b c : ℕ} (h : fits k a b c = true) :
    ThreePathFits k a b c := by
  obtain ⟨⟨x, y, z⟩, member, checks⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
  exact ⟨x, y, z, slots_of_mem_totals member, checks.1.1, checks.1.2, checks.2⟩

private theorem fits_mono {k a b c x y z : ℕ}
    (h : ThreePathFits k x y z) (ha : a ≤ x) (hb : b ≤ y) (hc : c ≤ z) :
    ThreePathFits k a b c := by
  obtain ⟨X, Y, Z, slots, hx, hy, hz⟩ := h
  exact ⟨X, Y, Z, slots, ha.trans hx, hb.trans hy, hc.trans hz⟩

private theorem fits_succ {k a b c minimum : ℕ}
    (ha : minimum ≤ a) (hb : minimum ≤ b) (hc : minimum ≤ c)
    (large : 3 * (delayTwoWidth k + minimum) ≤ a + b + c + 2)
    (next : ∀ x y z, minimum ≤ x → minimum ≤ y → minimum ≤ z →
      x + y + z + delayTwoWidth k = a + b + c → ThreePathFits k x y z) :
    ThreePathFits (k + 1) a b c := by
  by_cases left : delayTwoWidth k + minimum ≤ a
  · have widthLe : delayTwoWidth k ≤ a := by omega
    obtain ⟨x, y, z, slots, hx, hy, hz⟩ := next (a - delayTwoWidth k) b c
      (by omega) hb hc (by omega)
    exact ⟨x + delayTwoWidth k, y, z, slots.left, by omega, hy, hz⟩
  by_cases middle : delayTwoWidth k + minimum ≤ b
  · have widthLe : delayTwoWidth k ≤ b := by omega
    obtain ⟨x, y, z, slots, hx, hy, hz⟩ := next a (b - delayTwoWidth k) c
      ha (by omega) hc (by omega)
    exact ⟨x, y + delayTwoWidth k, z, slots.middle, hx, by omega, hz⟩
  · have right : delayTwoWidth k + minimum ≤ c := by omega
    obtain ⟨x, y, z, slots, hx, hy, hz⟩ := next a b (c - delayTwoWidth k)
      ha hb (by omega) (by omega)
    exact ⟨x, y, z + delayTwoWidth k, slots.right, hx, hy, by omega⟩

private def checkBase (k total minimum : ℕ) : Bool :=
  (List.range (total + 1)).all fun a =>
    (List.range (total + 1 - a)).all fun b =>
      let c := total - a - b
      !(minimum ≤ a && minimum ≤ b && minimum ≤ c) || fits k a b c

private theorem base_sound {k total minimum a b c : ℕ}
    (check : checkBase k total minimum = true)
    (ha : minimum ≤ a) (hb : minimum ≤ b) (hc : minimum ≤ c)
    (sum : a + b + c = total) : ThreePathFits k a b c := by
  have outer := List.all_eq_true.mp check a (List.mem_range.mpr (by omega))
  have inner := List.all_eq_true.mp outer b (List.mem_range.mpr (by omega))
  have diff : total - a - b = c := by omega
  rw [diff] at inner
  exact fits_sound (by simpa [ha, hb, hc] using inner)

private theorem width_le (k : ℕ) : delayTwoWidth k ≤ k + 1 := by
  unfold delayTwoWidth
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
private theorem exact_at_seven : checkBase 7 25 3 = true := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
private theorem slack_at_six : checkBase 6 17 1 = true := by decide

private theorem fits_exact (k : ℕ) (hk : 7 ≤ k) :
    ∀ a b c, 3 ≤ a → 3 ≤ b → 3 ≤ c → a + b + c = walkCapacity 2 k →
      ThreePathFits k a b c := by
  induction k, hk using Nat.le_induction with
  | base => exact fun a b c ha hb hc sum =>
      base_sound exact_at_seven ha hb hc (sum.trans (by decide))
  | succ k hk ih =>
    intro a b c ha hb hc sum
    apply fits_succ ha hb hc _ _
    · have bound := sq_le_weighted_walkCapacity (by decide : 0 < 2) (k + 1)
      have prod := Nat.mul_le_mul_right (k + 1) (show 8 ≤ k + 1 by omega)
      rw [← pow_two] at prod
      have width := width_le k
      omega
    · intro x y z hx hy hz same
      apply ih x y z hx hy hz
      rw [walkCapacity_succ] at sum
      change a + b + c = walkCapacity 2 k + delayTwoWidth k at sum
      omega

private theorem fits_with_slack (k : ℕ) (hk : 6 ≤ k) :
    ∀ a b c, 1 ≤ a → 1 ≤ b → 1 ≤ c → a + b + c + 1 = walkCapacity 2 k →
      ThreePathFits k a b c := by
  induction k, hk using Nat.le_induction with
  | base => exact fun a b c ha hb hc sum =>
      base_sound slack_at_six ha hb hc (by
        have h : walkCapacity 2 6 = 18 := by decide
        omega)
  | succ k hk ih =>
    intro a b c ha hb hc sum
    apply fits_succ ha hb hc _ _
    · have bound := sq_le_weighted_walkCapacity (by decide : 0 < 2) (k + 1)
      have prod := Nat.mul_le_mul_right (k + 1) (show 7 ≤ k + 1 by omega)
      rw [← pow_two] at prod
      have width := width_le k
      omega
    · intro x y z hx hy hz same
      apply ih x y z hx hy hz
      rw [walkCapacity_succ] at sum
      change a + b + c + 1 = walkCapacity 2 k + delayTwoWidth k at sum
      omega

/-- Total capacity suffices for three paths of size at least three from seven slots onward. -/
theorem three_paths_fit_at_capacity {k a b c : ℕ}
    (hk : 7 ≤ k) (ha : 3 ≤ a) (hb : 3 ≤ b) (hc : 3 ≤ c)
    (bound : a + b + c ≤ walkCapacity 2 k) : ThreePathFits k a b c := by
  let c' := walkCapacity 2 k - a - b
  have increase : c ≤ c' := by dsimp [c']; omega
  have exactCap : a + b + c' = walkCapacity 2 k := by dsimp [c']; omega
  exact fits_mono (fits_exact k hk a b c' ha hb (hc.trans increase) exactCap) le_rfl le_rfl increase

/-- One unit of spare capacity suffices for arbitrary positive path sizes from six slots onward. -/
theorem three_paths_fit_with_slack {k a b c : ℕ}
    (hk : 6 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (bound : a + b + c < walkCapacity 2 k) : ThreePathFits k a b c := by
  let c' := walkCapacity 2 k - a - b - 1
  have increase : c ≤ c' := by dsimp [c']; omega
  have exactCap : a + b + c' + 1 = walkCapacity 2 k := by dsimp [c']; omega
  exact fits_mono (fits_with_slack k hk a b c' ha hb (hc.trans increase) exactCap) le_rfl le_rfl increase

end YuWeightedBurning

#print axioms YuWeightedBurning.three_paths_fit_at_capacity
#print axioms YuWeightedBurning.three_paths_fit_with_slack
