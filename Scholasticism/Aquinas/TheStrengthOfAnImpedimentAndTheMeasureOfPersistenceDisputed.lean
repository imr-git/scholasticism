import Scholasticism.Aquinas.ExternalImpedimentsTheMutableWillAndTheGiftOfPerseveranceDisputed

namespace Aquinas.TheStrengthOfAnImpedimentAndTheMeasureOfPersistenceDisputed

/-- II-II.138.1, arg. 1. The objection assigns the Gloss’s explanation of 1 Corinthians 6 to the subject of chastity. Moving to an exclusion of perseverance requires assuming that the Gloss exhausts the senses of the Latin term. The proof represents this dependency in the objector’s inference. -/
theorem the_glosss_sexual_sense_of_molles_in_first_corinthians_does_not_by_itself_determine_the_scope_of_the_ethical_term
    {A : Type}
    (underEthicalTerm underGloss opposesPerseverance : A → Prop)
    (act : A)
    (designation : underEthicalTerm act)
    (allUses : ∀ a, underEthicalTerm a → underGloss a)
    (exclusive : ∀ a, underGloss a → ¬ opposesPerseverance a) :
    ¬ opposesPerseverance act := exclusive act (allUses act designation)

/-- II-II.138.1, arg. 2. The objector reads Aristotle’s delicacy through the pleasure sought. Aquinas also considers the effort a person is unwilling to bear. The same case can therefore invite two different questions. -/
theorem classifying_delicacy_under_intemperance_would_remove_the_role_of_perseverance_only_under_an_exclusive_classification
    {A : Type}
    (sensitiveToPleasure avoidsEffort : A → Prop)
    (difficultCase : A)
    (pleasure : sensitiveToPleasure difficultCase)
    (work : avoidsEffort difficultCase) :
    ¬ (∀ a, sensitiveToPleasure a → ¬ avoidsEffort a) := fun h => h difficultCase pleasure work

/-- II-II.138.1, arg. 3. The objection appeals to Aristotle on play and to eutrapelia, the virtue that regulates it. An inference excluding any issue of perseverance needs every fault in play to have that single aspect. -/
theorem an_excess_in_play_can_be_opposed_to_ready_wit_while_the_desire_for_rest_is_a_further_consideration
    {A : Type}
    (excessivePlay concernsWit concernsPersistence : A → Prop)
    (pastime : A)
    (play : excessivePlay pastime)
    (moderation : ∀ a, excessivePlay a → concernsWit a)
    (onlyOne : ∀ a, concernsWit a → ¬ concernsPersistence a) :
    ¬ concernsPersistence pastime := onlyOne pastime (moderation pastime play)

/-- II-II.138.1, s. c.. The contrary cites Ethics 7. Aquinas’s qualification of the weakness of the impediment excludes a universal attribution of excessive yielding to every person who gave way. The argument does not require an estimate of the moral character of a particular historical person. -/
theorem aristotles_opposition_to_perseverance_requires_attention_to_the_strength_of_what_overcame_the_agent
    {A : Type}
    (yields weakImpediment excessiveYielding : A → Prop)
    (severe : A)
    (givesWay : yields severe)
    (overwhelming : ¬ weakImpediment severe)
    (criterion : ∀ a, excessiveYielding a → weakImpediment a) :
    ¬ (∀ a, yields a → excessiveYielding a) := Aquinas.FailuresOfPersistence.yielding_under_overwhelming_pressure_does_not_establish_excessive_softness yields weakImpediment excessiveYielding severe givesWay overwhelming criterion

/-- II-II.138.1, ad 1. Aquinas proposes habituation and bodily disposition, then cites Aristotle for a comparison of women and men. The selected proof reconstructs the habituation route in a single case and its logical independence of the separate constitutional premise. The sex-based generalization is an attributed historical premise and is not established by the reconstruction. -/
theorem a_habituation_explanation_of_sensitivity_to_lost_pleasure_leaves_a_distinct_constitutional_explanation_undetermined
    {P : Type}
    (accustomedToPleasure findsItsAbsenceHard constitutionalCause : P → Prop)
    (person : P)
    (habit : accustomedToPleasure person)
    (influence : ∀ p, accustomedToPleasure p → findsItsAbsenceHard p)
    (independentCase : ¬ constitutionalCause person) :
    ∃ p, findsItsAbsenceHard p ∧ ¬ constitutionalCause p := ⟨person,influence person habit,independentCase⟩

/-- II-II.138.1, ad 2. The reply uses the figure of delicacy in Deuteronomy 28. It relates labor as an impediment to enjoyment to distress over the enjoyment now missing. The proof keeps the cause and the loss in separate argument places. -/
theorem the_toils_that_reduce_an_enjoyment_can_be_distinguished_from_the_absence_of_enjoyment_that_results
    {A G : Type}
    (diminishes : A → G → Prop)
    (grievesAtAbsence : G → Prop)
    (findsBurdensome : A → Prop)
    (labor : A)
    (pleasure : G)
    (impediment : diminishes labor pleasure)
    (loss : grievesAtAbsence pleasure)
    (connection : ∀ a g, diminishes a g → grievesAtAbsence g → findsBurdensome a) :
    findsBurdensome labor := connection labor pleasure impediment loss

/-- II-II.138.1, ad 3. Aquinas distinguishes play as pleasure, regulated by eutrapelia, from play as sought relaxation. A case exceeding the measure in both respects can thus concern both virtues. -/
theorem the_pleasure_of_play_and_its_rest_from_labor_can_be_considered_separately_in_one_choice
    {A : Type}
    (excessivePleasure excessiveRest concernsWit concernsPersistence : A → Prop)
    (pastime : A)
    (play : excessivePleasure pastime)
    (repose : excessiveRest pastime)
    (wit : ∀ a, excessivePleasure a → concernsWit a)
    (steadfastness : ∀ a, excessiveRest a → concernsPersistence a) :
    concernsWit pastime ∧ concernsPersistence pastime := ⟨wit pastime play,steadfastness pastime repose⟩

theorem gregorys_classification_of_obstinacy_under_vainglory_can_be_recovered_from_the_seven_modes_of_self_display : ∃ mode, Aquinas.TheEndsOfCapitalVicesAndGregorysSevenDaughtersOfVaingloryDisputed.daughterAt mode = .obstinacy :=
  Aquinas.TheEndsOfCapitalVicesAndGregorysSevenDaughtersOfVaingloryDisputed.gregorys_seven_daughters_are_classified_by_three_forms_of_direct_display_and_four_forms_of_refusal_to_yield.1 .obstinacy

/-- II-II.138.2, arg. 2. The objection notes Aristotle’s description of pleasure in victory and distress at refutation. A person can yield to the motive of winning precisely while insisting excessively on a judgment. The two measures can coexist. -/
theorem yielding_to_pleasure_in_winning_does_not_preclude_an_excess_of_adherence_to_ones_own_judgment
    {A : Type}
    (yieldsToPleasure insistsExcessively : A → Prop)
    (dispute : A)
    (motive : yieldsToPleasure dispute)
    (object : insistsExcessively dispute) :
    ¬ (∀ a, yieldsToPleasure a → ¬ insistsExcessively a) := fun h => h dispute motive object

/-- II-II.138.2, arg. 3. The objector compares persistence in the presence of pleasure, fear and anger. To assign the same direct contrary to every case requires equating this shared condition with the formal element for which each virtue is praised. -/
theorem the_firmness_shared_by_several_virtues_identifies_their_proper_acts_only_under_an_extra_assumption
    {V : Type}
    (staysFirm praisedPreciselyForPersistence : V → Prop)
    (temperance : V)
    (steadfast : staysFirm temperance)
    (equalityOfGround : ∀ v, staysFirm v → praisedPreciselyForPersistence v) :
    praisedPreciselyForPersistence temperance := equalityOfGround temperance steadfast

/-- II-II.138.2, s. c.. The contrary uses Cicero’s analogy of superstition with religion. The target term is someone’s continuing after appropriate grounds for persistence have ceased. The article’s prior test then supplies a counterexample to calling any continuance virtuous. -/
theorem ciceros_comparison_with_superstition_identifies_a_form_of_persistence_that_fails_the_due_measure
    {A : Type}
    (continues warranted virtuousPerseverance : A → Prop)
    (stubborn : A)
    (persistence : continues stubborn)
    (excess : ¬ warranted stubborn)
    (measure : ∀ a, virtuousPerseverance a → warranted a) :
    ∃ a, continues a ∧ ¬ virtuousPerseverance a := Aquinas.FailuresOfPersistence.stubborn_adherence_can_fail_the_measure_even_while_it_continues continues warranted virtuousPerseverance stubborn persistence excess measure

/-- II-II.138.2, ad 1. The reply distinguishes the desire to exhibit one’s distinction from the excess in remaining attached to one’s own opinion. The earlier ground-of-opposition lemma keeps the formal defect and the causal relation together. -/
theorem obstinacy_can_arise_from_desire_to_display_excellence_and_still_oppose_perseverance_by_its_own_species
    {V : Type}
    (tooPersistent seeksDisplay directlyOpposesPerseverance linkedToVainglory : V → Prop)
    (obstinacy : V)
    (excess : tooPersistent obstinacy)
    (motive : seeksDisplay obstinacy)
    (directGround : ∀ v, tooPersistent v → directlyOpposesPerseverance v)
    (causalGround : ∀ v, seeksDisplay v → linkedToVainglory v) :
    directlyOpposesPerseverance obstinacy ∧ linkedToVainglory obstinacy := Aquinas.AJustPersonsFearAndTheTwoMeasuresOfFortitudeDisputed.a_direct_defect_in_a_virtues_matter_is_compatible_with_another_defect_in_its_causes tooPersistent seeksDisplay directlyOpposesPerseverance linkedToVainglory obstinacy excess motive directGround causalGround

/-- II-II.138.2, ad 2. Aquinas grants that both the persevering and the obstinate may take pleasure in the end sought. In the former case continuance remains warranted; in the latter the desire to win can carry the person beyond the due measure. The two cases defeat the inference from delight alone. -/
theorem pleasure_in_a_chosen_end_is_compatible_with_opposite_evaluations_of_warranted_and_stubborn_continuance
    {A : Type}
    (pleasedByEnd warranted : A → Prop)
    (sound stubborn : A)
    (right : pleasedByEnd sound ∧ warranted sound)
    (excess : pleasedByEnd stubborn ∧ ¬ warranted stubborn) :
    (∃ a, pleasedByEnd a ∧ warranted a) ∧ ¬ (∀ a, pleasedByEnd a → warranted a) := ⟨⟨sound,right⟩,fun h => excess.2 (h stubborn excess.1)⟩

/-- II-II.138.2, ad 3. Aquinas distinguishes persistence as the special end from being stable in the exercise of some other virtue, such as overcoming a pleasure. A case with such a different proper end separates the wider characteristic from the specific one. -/
theorem persisting_is_the_specific_ground_of_praise_for_perseverance_although_other_virtues_can_also_remain_firm
    {V : Type}
    (remainsFirm praisedForPersistence : V → Prop)
    (continence : V)
    (steadfast : remainsFirm continence)
    (distinctAim : ¬ praisedForPersistence continence) :
    ¬ (∀ v, remainsFirm v → praisedForPersistence v) := fun h => distinctAim (h continence steadfast)

end Aquinas.TheStrengthOfAnImpedimentAndTheMeasureOfPersistenceDisputed
