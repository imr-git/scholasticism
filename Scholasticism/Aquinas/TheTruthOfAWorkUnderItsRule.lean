import Scholasticism.Aquinas.JusticeInDistributionAndTheGroundOfWhatIsDue

namespace Aquinas.Prima

/-- ST I. 21.2, arg. 1 Anselm on rectitude of will. -/
theorem locating_justice_in_the_will_and_truth_in_the_intellect_excludes_their_connection_only_under_an_exclusivity_rule
    (Kind : Type)
    (justice : Kind)
    (inWill inReason trueAsMeasured : Kind → Prop)
    (anselm : inWill justice)
    (disjoint : ∀ x, inWill x → ¬ inReason x)
    (aristotle : ∀ x, trueAsMeasured x → inReason x)
    : ¬ trueAsMeasured justice := fun h => disjoint _ anselm (aristotle _ h)

/-- ST I. 21.2, arg. 2 The virtue between boastfulness and false modesty. -/
theorem distinguishing_the_virtue_of_truthfulness_excludes_the_truth_of_justice_only_if_every_true_act_is_self_disclosure
    (Kind : Type)
    (justWork : Kind)
    (selfDisclosure trueAsWork : Kind → Prop)
    (division : ¬ selfDisclosure justWork)
    (reduction : ∀ x, trueAsWork x → selfDisclosure x)
    : ¬ trueAsWork justWork := fun h => division (reduction _ h)

/-- ST I. 21.2, s. c. Two pairs in the Psalm. -/
theorem the_psalm_yields_a_meeting_of_mercy_and_justice_under_aquinass_interpretation_of_its_word_truth
    (Kind : Type)
    (mercy truth justice peace : Kind)
    (meets kisses : Kind → Kind → Prop)
    (reading : Kind → Kind)
    (verse : meets mercy truth ∧ kisses justice peace)
    (sense : reading truth = justice)
    (interpretation : ∀ x, meets mercy x → meets mercy (reading x))
    : meets mercy justice ∧ kisses justice peace := ⟨sense ▸ (interpretation _ verse.1),verse.2⟩

/-- ST I. 21.2, co. A model for the two directions of truth. -/
theorem the_artisans_work_and_the_observers_knowledge_can_conform_to_one_another_under_opposite_directions_of_measurement
    (Person Kind : Type)
    (house : Person)
    (maker observer : Kind)
    (originates conforms trueRelative observed : Person → Kind → Prop)
    (trueReport : Kind → Person → Prop)
    (production : originates house maker)
    (rule : ∀ x i, originates x i → conforms x i → trueRelative x i)
    (art : conforms house maker)
    (outsider : ¬ originates house observer)
    (perception : observed house observer)
    (faithful : ∀ x i, observed x i → trueReport i x)
    : trueRelative house maker ∧ trueReport observer house ∧ ¬ originates house observer := by
  have h := a_house_is_measured_by_the_builders_concept_even_when_a_spectator_also_knows_it Person Kind house maker observer originates conforms trueRelative observed production rule art outsider perception
  exact ⟨h.1,faithful _ _ h.2.1,h.2.2⟩

/-- ST I. 21.2, co. The law as the producer’s measure. -/
theorem the_work_called_just_meets_the_measure_of_truth_because_its_order_agrees_with_wisdom
    (Person Kind : Type)
    (wisdom : Kind)
    (just trueAsWork : Person → Prop)
    (orderedBy agrees : Person → Kind → Prop)
    (distribution : ∀ x, just x → orderedBy x wisdom)
    (norm : ∀ x f, orderedBy x f → agrees x f)
    (account : ∀ x, agrees x wisdom → trueAsWork x)
    : ∀ x, just x → trueAsWork x := fun x h => account _ (justice_as_conformity_to_wisdom Person Kind wisdom just orderedBy agrees distribution norm x h)

/-- ST I. 21.2, ad 1 Rule and command. -/
theorem an_intellectual_rule_and_a_voluntary_command_can_regulate_the_same_just_work
    (Kind : Type)
    (work law commandAct : Kind)
    (prescribes executes : Kind → Kind → Prop)
    (intellectual voluntary : Kind → Prop)
    (lawgiver : intellectual law ∧ prescribes law work)
    (agency : voluntary commandAct ∧ executes commandAct work)
    : (∃ r, intellectual r ∧ prescribes r work) ∧ (∃ c, voluntary c ∧ executes c work) := ⟨⟨law,lawgiver⟩,⟨commandAct,agency⟩⟩

/-- ST I. 21.2, ad 2 A truthful speaker and a well-made work. -/
theorem agreement_of_a_sign_with_what_it_signifies_and_agreement_of_a_work_with_its_rule_have_different_domains
    (Kind : Type)
    (speech work : Kind)
    (matchesPerson matchesRule selfReport : Kind → Prop)
    (testimony : selfReport speech ∧ matchesPerson speech)
    (workmanship : matchesRule work ∧ ¬ selfReport work)
    : (∃ x, selfReport x ∧ matchesPerson x) ∧ ¬ (∀ x, matchesRule x → selfReport x) := ⟨⟨speech,testimony⟩,fun h => workmanship.2 (h _ workmanship.1)⟩

end Aquinas.Prima
