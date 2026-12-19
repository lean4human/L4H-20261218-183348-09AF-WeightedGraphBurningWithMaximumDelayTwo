import WalkCalendar

namespace YuWeightedBurning

theorem walk_steps {V : Type*} {G : SimpleGraph V} {a b : V} (p : G.Walk a b)
    (i : ℕ) : p.getVert i = p.getVert (i + 1) ∨ G.Adj (p.getVert i) (p.getVert (i + 1)) := by
  by_cases hi : i < p.length
  · exact Or.inr (p.adj_getVert_succ hi)
  · exact Or.inl ((p.getVert_of_length_le (i := i) (by omega)).trans
      (p.getVert_of_length_le (i := i + 1) (by omega)).symm)

theorem index_of_mem_support {V : Type*} {G : SimpleGraph V} {a b v : V}
    (p : G.Walk a b) (h : v ∈ p.support) : ∃ i < p.length + 1, p.getVert i = v := by
  classical
  refine ⟨p.support.idxOf v, ?_, p.getVert_support_idxOf h⟩
  simpa only [SimpleGraph.Walk.length_support] using List.idxOf_lt_length_iff.mpr h

/-- Two vertex-disjoint spanning paths give the conjectural deadline for every delay bound at least two. -/
theorem ceiling_of_disjoint_path_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} {W : ℕ} (hW : 2 ≤ W) (delay : ∀ v, w v ≤ W)
    {a b c d : V} (p : G.Walk a b) (q : G.Walk c d) (hp : p.IsPath) (hq : q.IsPath)
    (disjoint : ∀ v, v ∈ p.support → v ∉ q.support)
    (covers : ∀ v, v ∈ p.support ∨ v ∈ q.support) :
    ∃ S : Calendar V, Legal G w S ∧ Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * W)⌉₊ := by
  classical
  let k := ⌈Real.sqrt ((Fintype.card V : ℝ) * W)⌉₊
  have ceilBound : Real.sqrt ((Fintype.card V : ℝ) * W) ≤ k := Nat.le_ceil _
  have square := Real.sq_sqrt (show 0 ≤ (Fintype.card V : ℝ) * W by positivity)
  have enough : Fintype.card V * W ≤ k^2 := by
    exact_mod_cast (show (Fintype.card V : ℝ) * W ≤ (k : ℝ)^2 by
      nlinarith [Real.sqrt_nonneg ((Fintype.card V : ℝ) * W)])
  have card_le : Fintype.card V ≤ walkCapacity W k := by
    have weighted := enough.trans (sq_le_weighted_walkCapacity (by omega : 0 < W) k)
    rw [Nat.mul_comm W (walkCapacity W k)] at weighted
    exact Nat.le_of_mul_le_mul_right weighted (by omega)
  have hdisjoint : Disjoint p.support.toFinset q.support.toFinset := by
    rw [Finset.disjoint_left]
    simpa using disjoint
  have lengths : p.length + 1 + (q.length + 1) ≤ Fintype.card V := by
    have bound := Finset.card_le_univ (p.support.toFinset ∪ q.support.toFinset)
    rw [Finset.card_union_of_disjoint hdisjoint, List.toFinset_card_of_nodup hp.support_nodup,
      List.toFinset_card_of_nodup hq.support_nodup, SimpleGraph.Walk.length_support,
      SimpleGraph.Walk.length_support] at bound
    exact bound
  change ∃ S : Calendar V, Legal G w S ∧ Completes G w S k
  exact legal_calendar_of_two_covering_walks p.getVert q.getVert (walk_steps p) (walk_steps q)
    delay hW (fun v => (covers v).imp (index_of_mem_support p) (index_of_mem_support q))
    (lengths.trans card_le)

theorem delayTwo_of_disjoint_path_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → ℕ} (delay : maximumDelay w = 2)
    {a b c d : V} (p : G.Walk a b) (q : G.Walk c d) (hp : p.IsPath) (hq : q.IsPath)
    (disjoint : ∀ v, v ∈ p.support → v ∉ q.support)
    (covers : ∀ v, v ∈ p.support ∨ v ∈ q.support) :
    ∃ S : Calendar V, Legal G w S ∧
      Completes G w S ⌈Real.sqrt ((Fintype.card V : ℝ) * maximumDelay w)⌉₊ := by
  exact ceiling_of_disjoint_path_cover (by omega : 2 ≤ maximumDelay w)
    (fun v => Finset.le_sup (f := w) (Finset.mem_univ v)) p q hp hq disjoint covers

end YuWeightedBurning

#print axioms YuWeightedBurning.ceiling_of_disjoint_path_cover
#print axioms YuWeightedBurning.delayTwo_of_disjoint_path_cover
