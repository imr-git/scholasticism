import Scholasticism.Aquinas.MoralHatred

namespace Aquinas.DepartureAndTheEndOfTheJourney

/-- I-II.29.2 arg. 1, ad 1. Aquinas includes species of numbers in
his examples. The successor construction gives a concrete test of the
distinction between standing under the same genus and depending on
an earlier term in a specified construction. -/
theorem two_numbers_of_the_same_kind_can_stand_in_an_asymmetric_construction_order :
    ∃ first second : Nat, (0 < first ∧ 0 < second) ∧
      second = first.succ ∧ ¬ (∃ k : Nat, first = second + k.succ) := by
  refine ⟨2, 3, ⟨by decide, by decide⟩, rfl, ?_⟩
  rintro ⟨k, eq⟩
  omega

/-- I-II.29.2 arg. 2, co., ad 2. Contrariety at a fixed object
does not preclude hating an impediment because of another loved good.
It does require the two terms of that account to be distinct under
the same respect. -/
theorem contrary_affects_of_the_same_object_are_compatible_with_loving_a_good_and_hating_its_obstacle
    {P G : Type} (p : P) (obstacle : G) (hates loves fitting : P → G → Prop) (impedes : G → G → Prop)
    (repels : ∀ x y, hates x y → ∃ z, impedes y z ∧ fitting x z)
    (affection : ∀ x z, fitting x z → loves x z) (hatred : hates p obstacle)
    (sameRespect : ∀ x y, loves x y → ¬ hates x y) :
    ¬ loves p obstacle ∧ ∃ g, loves p g ∧ ¬ hates p g ∧ impedes obstacle g ∧ g ≠ obstacle := by
  obtain ⟨g, love, blocks⟩ := Aquinas.MoralHatred.hatred_presupposes_a_loved_good
    hates loves fitting impedes p obstacle repels affection hatred
  exact ⟨fun h => sameRespect p obstacle h hatred, g, love, sameRespect p g love,
    blocks, fun eq => sameRespect p obstacle (eq ▸ love) hatred⟩

/-- I-II.29.2 arg. 3, ad 3. Leave one terminus to reach the other.
A departure earlier in execution can be later in the order in which
its reason is given. A single comparison of times cannot encode both
orders in this case. -/
theorem leaving_one_terminus_first_in_execution_does_not_make_it_first_in_intention
    {E : Type} (leave arrive : E) (time : E → Nat) (forSakeOf : E → E → Prop)
    (earlier : time leave < time arrive) (purpose : forSakeOf leave arrive)
    (oneWay : ∀ a b, forSakeOf a b → ¬ forSakeOf b a) :
    (time leave < time arrive ∧ forSakeOf leave arrive) ∧
    ¬ (∀ a b, time a < time b → forSakeOf b a) ∧ leave ≠ arrive := by
  exact ⟨⟨earlier, purpose⟩, fun all => oneWay leave arrive purpose (all leave arrive earlier),
    fun same => Nat.lt_irrefl _ (same ▸ earlier)⟩

/-- I-II.29.2 s.c. The appeal to Augustine needs a premise about all
affections to cover hatred. His four named examples alone leave that
instance logically open. The finite model reserves four indices for
the named affections and a fifth for hatred. -/
theorem augustines_four_named_affections_require_a_general_premise_to_extend_the_conclusion_to_hatred :
    (∃ fromLove : Fin 5 → Prop, (∀ i, i.val < 4 → fromLove i) ∧ ¬ fromLove 4) ∧
    (∀ affection fromLove : Fin 5 → Prop,
      (∀ i, affection i → fromLove i) → affection 4 → fromLove 4) := by
  exact ⟨⟨fun i => i.val < 4, fun _ witness => witness, by decide⟩,
    fun _ _ general instanceAtFour => general 4 instanceAtFour⟩

end Aquinas.DepartureAndTheEndOfTheJourney
