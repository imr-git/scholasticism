import Scholasticism.Aquinas.TheIntegrityOfTheWorldAndItsUltimatePerfection

namespace Aquinas.Prima

/-- ST I. 73.2, arg. 1 The Father works until now. -/
theorem the_fathers_continuing_work_in_john_excludes_rest_from_every_activity_when_rest_is_read_without_a_restriction
    (Kind : Type)
    (conserving : Kind)
    (continues : Kind → Prop)
    (absoluteRest : Prop)
    (gospel : continues conserving)
    (universal : absoluteRest → (∀ w, ¬ continues w))
    : ¬ absoluteRest ∧ (∃ w, continues w) := by
  exact ⟨fun h => universal h _ gospel,⟨_,gospel⟩⟩

/-- ST I. 73.2, arg. 2 Must there have been weariness?. -/
theorem rest_understood_only_as_recovery_from_motion_or_fatigue_cannot_apply_to_an_immutable_unwearied_creator
    (moved labored rest : Prop)
    (unchanged : ¬ moved)
    (effortless : ¬ labored)
    (reading : rest → moved ∨ labored)
    : ¬ rest ∧ (rest → ¬ (rest → moved ∨ labored)) := by
  have n := fun h => (reading h).elim unchanged effortless
  exact ⟨n,fun h => False.elim (n h)⟩

/-- ST I. 73.2, arg. 3 Testing a general causative paraphrase. -/
theorem reading_every_divine_verb_as_causing_a_human_to_perform_its_action_would_misread_the_creation_clause
    (Kind : Type)
    (creating : Kind)
    (attributedToGod humanEnabled : Kind → Prop)
    (creation : attributedToGod creating)
    (incommunicable : ¬ humanEnabled creating)
    : (attributedToGod creating ∧ ¬ humanEnabled creating) ∧ ¬ (∀ a, attributedToGod a → humanEnabled a) := by
  exact ⟨⟨creation,incommunicable⟩,fun all => incommunicable (all _ creation)⟩

/-- ST I. 73.2, s. c. Rest from his work. -/
theorem genesis_specifies_what_god_rests_from_and_john_can_specify_a_different_work_that_continues
    (Person Kind : Type)
    (creatures creator : Person)
    (praise institute govern : Kind)
    (continues restsFrom : Person → Kind → Prop)
    (cry : continues creatures praise)
    (lexical : ∀ a w, restsFrom a w ↔ ¬ continues a w)
    (noNew : ¬ continues creator institute)
    (gospel : continues creator govern)
    : (restsFrom creator institute ∧ ¬ restsFrom creator govern ∧ institute ≠ govern) ∧ ¬ (∀ w, restsFrom creator w) := by
  have h := Lombard.the_unceasing_acclamation_in_revelation_illustrates_rest_with_respect_to_a_specified_work creatures creator praise institute govern continues restsFrom cry lexical noNew gospel
  exact ⟨⟨h.1.2.1,h.1.2.2,h.2.1⟩,fun all => h.1.2.2 (all _)⟩

/-- ST I. 73.2, co. Two meanings of divine rest. -/
theorem rest_from_wholly_new_institution_and_rest_in_divine_sufficiency_follow_from_different_premises
    (Kind : Type)
    (work : Kind)
    (subsequent instituted needed : Kind → Prop)
    (enjoysSelf : Prop)
    (continuity : ∀ x, subsequent x → instituted x)
    (delight : enjoysSelf)
    (full : enjoysSelf → (∀ x, ¬ needed x))
    (later : subsequent work)
    : (instituted work ∧ ¬ needed work) ∧ (¬ (∃ x, subsequent x ∧ ¬ instituted x)) ∧ (∀ x, ¬ needed x) := by
  have h := seventh_day_rest_and_divine_sufficiency Kind subsequent instituted needed enjoysSelf continuity delight full
  exact ⟨⟨continuity _ later,h.2 _⟩,h⟩

/-- ST I. 73.2, co. After creation and from the works. -/
theorem eternal_self_enjoyment_can_be_described_after_the_completed_works_without_having_begun_after_them
    (Kind : Type)
    (before after : Kind)
    (enjoysSelf completed : Kind → Prop)
    (always : ∀ t, enjoysSelf t)
    (work : ¬ completed before ∧ completed after)
    : (enjoysSelf before ∧ enjoysSelf after ∧ before ≠ after) ∧ ¬ (∀ t, enjoysSelf t → completed t) := by
  exact ⟨⟨always _,always _,fun e => work.1 (e.symm ▸ work.2)⟩,fun all => work.1 (all _ (always _))⟩

/-- ST I. 73.2, ad 1 Augustine’s comparison with the builder. -/
theorem continuing_to_sustain_what_was_already_instituted_is_required_by_a_creatures_subsistence_on_the_seventh_day
    (Person Kind : Type)
    (creature house : Person)
    (seventh : Kind)
    (subsists sustained established attended : Person → Kind → Prop)
    (existence : subsists creature seventh)
    (dependence : ∀ k t, subsists k t → sustained k t)
    (cessation : ∀ k, ¬ established k seventh)
    (building : subsists house seventh)
    (departs : ¬ attended house seventh)
    : (sustained creature seventh ∧ ¬ established creature seventh) ∧ (subsists house seventh ∧ ¬ attended house seventh) ∧ ¬ (∀ k, ¬ sustained k seventh) := by
  have h := Lombard.the_builders_departure_from_a_standing_house_does_not_model_the_creators_withdrawal_from_a_subsisting_creature creature house seventh subsists sustained established attended existence dependence cessation building departs
  exact ⟨h.1,h.2.1,h.2.2.2⟩

/-- ST I. 73.2, ad 2 What the two rests oppose. -/
theorem cessation_of_initial_production_and_absence_of_outward_need_do_not_require_a_prior_bodily_effort
    (institutes outwardNeed fatigue : Prop)
    (cessation : ¬ institutes)
    (fullness : ¬ outwardNeed)
    (immutability : ¬ fatigue)
    : (¬ institutes ∧ ¬ outwardNeed) ∧ ¬ ((¬ institutes ∧ ¬ outwardNeed) → fatigue) := by
  exact ⟨⟨cessation,fullness⟩,fun all => immutability (all ⟨cessation,fullness⟩)⟩

/-- ST I. 73.2, ad 3 The principal and the derivative interpretation. -/
theorem the_creatures_rest_caused_by_god_can_be_a_second_sense_because_god_himself_is_already_the_object_of_both_rests
    (Kind : Type)
    (god human : Kind)
    (enjoys : Kind → Kind → Prop)
    (grantsRest : Kind → Kind → Prop)
    (self : enjoys god god)
    (gift : grantsRest god human)
    (cause : ∀ x y, grantsRest x y → enjoys y x)
    (creature : human ≠ god)
    : (enjoys god god ∧ enjoys human god ∧ human ≠ god) ∧ (∃ x, x ≠ god ∧ enjoys x god) := by
  have rest := cause _ _ gift
  exact ⟨⟨self,rest,creature⟩,⟨_,creature,rest⟩⟩

end Aquinas.Prima
