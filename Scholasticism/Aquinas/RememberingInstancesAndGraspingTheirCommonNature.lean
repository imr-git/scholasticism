import Scholasticism.Aquinas.BodyAndPleasure

namespace Aquinas.RememberingInstancesAndGraspingTheirCommonNature

/-- I–II.3.6 co. Posterior Analytics II.19 distinguishes many remembered particulars from the universal established in the soul. For any history of bounded remembered instances exhibit a model in which further instances fall under that kind. -/
theorem a_kind_can_extend_beyond_all_the_particulars_retained_in_an_experience
    (first bound : Nat) (remembered : Nat → Prop) (kept : remembered first)
    (finiteRange : ∀ n, remembered n → n ≤ bound) :
    ∃ kind : Nat → Prop, kind first ∧ remembered first ∧
      (∀ n, remembered n → kind n) ∧
      ∀ k, ∃ n, k < n ∧ kind n ∧ ¬ remembered n := by
  obtain ⟨_, kind, _, _, all, beyond⟩ :=
    Aquinas.BodyAndPleasure.no_single_sensed_instance_exhausts_an_unbounded_concepts_extension first
  refine ⟨kind, all first, kept, fun n _ => all n, ?_⟩
  intro k
  obtain ⟨n, above, fits, _⟩ := beyond (max k bound)
  exact ⟨n, Nat.lt_of_le_of_lt (Nat.le_max_left _ _) above, fits,
    fun h => (Nat.not_lt_of_ge (finiteRange n h))
      (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) above)⟩

end Aquinas.RememberingInstancesAndGraspingTheirCommonNature
