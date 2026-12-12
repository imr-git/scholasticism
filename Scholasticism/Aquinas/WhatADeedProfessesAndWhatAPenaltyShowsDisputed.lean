import Scholasticism.Aquinas.AppealInNeedAndTheGroundsForAskingASignDisputed

namespace Aquinas.WhatADeedProfessesAndWhatAPenaltyShowsDisputed

/-- II-II.97.3, arg. 1. The objection treats doubt as belonging to unbelief. To exclude a fault against religion it would need faith and religion to be mutually exclusive descriptions of the act in question. -/
theorem a_doubt_contrary_to_faith_can_origin_a_deed_that_is_also_contrary_to_religion
    {A : Type}
    (arisesFromDoubt outwardIrreverence : A → Prop)
    (demand : A)
    (doubt : arisesFromDoubt demand)
    (act : outwardIrreverence demand) :
    ¬ (∀ a, arisesFromDoubt a → ¬ outwardIrreverence a) := fun h => h demand doubt act

/-- II-II.97.3, arg. 2. The objection invokes the gloss on Sirach 18 and treats the failure as presumption opposed to hope. The origin of an act in presumption does not exclude its expressing irreverence. -/
theorem a_presumptuous_motive_may_lead_to_an_irreverent_way_of_praying
    {A : Type}
    (arisesFromPresumption irreverentPrayer : A → Prop)
    (unpreparedPetition : A)
    (origin : arisesFromPresumption unpreparedPetition)
    (manner : irreverentPrayer unpreparedPetition) :
    ∃ a, arisesFromPresumption a ∧ irreverentPrayer a := ⟨unpreparedPetition, origin, manner⟩

/-- II-II.97.3, arg. 3. The objection assigns deceptive speech to a vice against truth. To exclude a vice against religion it would also need the act’s deceit to exhaust what can specify the act. -/
theorem the_psalm_glosss_deceptive_request_tests_an_identification_of_the_immediate_object_with_deceit
    {A : Type}
    (deceitful opposedToTruth : A → Prop)
    (request : A)
    (gloss : deceitful request)
    (norm : ∀ a, deceitful a → opposedToTruth a) :
    opposedToTruth request := norm request gloss

/-- II-II.97.3, s. c.. The contrary joins the gloss’s judgment of a disordered petition to the earlier classification of proper petition as an act of religion. The relation of the particular demand to reverence supplies the middle term. -/
theorem an_improper_request_opposes_religion_insofar_as_it_directly_violates_the_reverence_of_petition
    {A : Type}
    (putsDivineExcellenceOnTrial irreverent opposesReligion : A → Prop)
    (demand : A)
    (test : putsDivineExcellenceOnTrial demand)
    (posture : ∀ a, putsDivineExcellenceOnTrial a → irreverent a)
    (virtue : ∀ a, irreverent a → opposesReligion a) :
    opposesReligion demand := Aquinas.TestingGod.putting_divine_excellence_on_trial_conflicts_with_reverence putsDivineExcellenceOnTrial irreverent opposesReligion demand test posture virtue

/-- II-II.97.3, ad 1. The reply distinguishes faith from its profession in signs. Something proceeding from doubt can additionally oppose religion through outward irreverence. -/
theorem an_outward_manifestation_of_doubt_can_be_judged_by_the_reverence_it_withholds
    {A : Type}
    (proceedsFromDoubt expressesIrreverence againstReligion : A → Prop)
    (test : A)
    (origin : proceedsFromDoubt test)
    (expression : expressesIrreverence test)
    (religion : ∀ a, expressesIrreverence a → againstReligion a) :
    proceedsFromDoubt test ∧ againstReligion test := ⟨origin, religion test expression⟩

/-- II-II.97.3, ad 2. Aquinas connects the refusal to do what one can to prepare for prayer with an implicit demand. Presumption or imprudence as a source leaves intact his argument about the manner owed to God. -/
theorem negligent_preparation_can_express_presumption_and_irreverence_under_two_different_descriptions
    {A : Type}
    (neglectsDuePreparation presumes irreverent : A → Prop)
    (prayer : A)
    (omission : neglectsDuePreparation prayer)
    (posture : presumes prayer)
    (dueCare : ∀ a, neglectsDuePreparation a → presumes a → irreverent a) :
    presumes prayer ∧ irreverent prayer := ⟨posture, dueCare prayer omission posture⟩

/-- II-II.97.3, ad 3. The reply locates the deceit of the words in relation to human beings, as accidental to testing God. Distinct recipients of a sign are therefore essential to the gloss’s application. -/
theorem the_human_observer_can_be_deceived_without_god_being_the_person_deceived
    {P : Type}
    (deceivedByAppearance : P → Prop)
    (neighbor god : P)
    (human : deceivedByAppearance neighbor)
    (divineKnowledge : ¬ deceivedByAppearance god) :
    neighbor ≠ god ∧ ¬ (∀ p, deceivedByAppearance p) := ⟨fun h => divineKnowledge (h ▸ human), fun h => divineKnowledge (h god)⟩

/-- II-II.97.4, arg. 1. The objection compares the reported punishments in Exodus 32 and the wilderness. A comparison of the punishments already reported establishes an order of gravity only through an additional premise. -/
theorem ranking_faults_by_punishment_requires_the_observed_penalty_to_exhaust_the_relevant_comparison
    {A : Type}
    (higherRecordedPenalty graverFault : A → A → Prop)
    (trial idolatry : A)
    (narratives : higherRecordedPenalty trial idolatry)
    (assumedMeasure : ∀ a b, higherRecordedPenalty a b → graverFault a b) :
    graverFault trial idolatry := assumedMeasure trial idolatry narratives

/-- II-II.97.4, arg. 2. The objection regards superstition as externally similar to religion. It would rank opposition by that resemblance only if resemblance of the outward deed fixed the moral comparison. -/
theorem the_inference_from_less_outward_similarity_to_greater_opposition_requires_an_ordering_by_appearance
    {A : Type}
    (lessResemblance moreOpposed : A → A → Prop)
    (test improperCult : A)
    (surface : lessResemblance test improperCult)
    (measure : ∀ a b, lessResemblance a b → moreOpposed a b) :
    moreOpposed test improperCult := measure test improperCult surface

/-- II-II.97.4, arg. 3. The objection invokes Malachi 1 on God as father. Its inference needs the distribution of honor among parents to preserve the rule about exclusive divine honor in the relevant respect. -/
theorem the_analogy_with_parental_honor_requires_the_same_exclusivity_as_the_divine_honor_under_discussion
    {P : Type}
    (receivesParentalHonor dueDivineHonor : P → Prop)
    (parent : P)
    (fitting : receivesParentalHonor parent)
    (created : ¬ dueDivineHonor parent) :
    ¬ (∀ p, receivesParentalHonor p → dueDivineHonor p) := fun h => created (h parent fitting)

/-- II-II.97.4, s. c.. The contrary cites the gloss’s ranking of attributing the Creator’s honor to a creature. The inference relies on what the act signifies about divine excellence. -/
theorem the_gloss_on_deuteronomy_orders_the_act_by_the_transfer_of_the_creators_distinctive_honor
    {A : Type}
    (transfersCreatorsHonor repudiatesUniqueHonor : A → Prop)
    (act : A)
    (misassignment : transfersCreatorsHonor act)
    (gloss : ∀ a, transfersCreatorsHonor a → repudiatesUniqueHonor a) :
    ∃ a, transfersCreatorsHonor a ∧ repudiatesUniqueHonor a := ⟨act, misassignment, gloss act misassignment⟩

/-- II-II.97.4, ad 1. Aquinas cites the further visitation in Exodus 32. If some punishment still remains under that reading, the observed penalty cannot by itself be identified with the full judgment. -/
theorem a_recorded_temporal_penalty_need_not_be_the_complete_penalty_in_the_period_comparison
    {A : Type}
    (recordedPenaltyExhaustive furtherVisitation : A → Prop)
    (goldenCalfEpisode : A)
    (exodus : furtherVisitation goldenCalfEpisode)
    (outstanding : ∀ a, furtherVisitation a → ¬ recordedPenaltyExhaustive a) :
    ¬ recordedPenaltyExhaustive goldenCalfEpisode := outstanding goldenCalfEpisode exodus

/-- II-II.97.4, ad 2. Aquinas grants an external similarity but orders the offenses by the relative opposition to reverence expressed in the act’s end. The foregoing result gives the comparison from his theological premises. -/
theorem the_comparison_by_the_acts_end_differs_from_its_resemblance_at_the_level_of_external_performance
    {A : Type}
    (manifestsSettledError manifestsDoubt : A → Prop)
    (furtherFromReverence graver : A → A → Prop)
    (improperCult trial : A)
    (errorAct : manifestsSettledError improperCult)
    (doubtAct : manifestsDoubt trial)
    (opposition : ∀ a b, manifestsSettledError a → manifestsDoubt b → furtherFromReverence a b)
    (gravity : ∀ a b, furtherFromReverence a b → graver a b) :
    graver improperCult trial := Aquinas.TestingGod.professing_contrary_error_and_professing_doubt_differ_in_gravity manifestsSettledError manifestsDoubt furtherFromReverence graver improperCult trial errorAct doubtAct opposition gravity

/-- II-II.97.4, ad 3. The reply contrasts parental honor, which can rightfully have several recipients, with the exclusive divine honor posited in the argument. An asymmetric allocation blocks the analogy of the objection. -/
theorem honor_shareable_among_parents_differs_from_an_honor_reserved_to_one_recipient
    {P : Type}
    (dueParentalHonor dueDivineHonor : P → Prop)
    (father mother god : P)
    (parents : dueParentalHonor father ∧ dueParentalHonor mother)
    (different : father ≠ mother)
    (exclusive : ∀ p, dueDivineHonor p → p = god) :
    (∃ p q, dueParentalHonor p ∧ dueParentalHonor q ∧ p ≠ q) ∧ (∀ p q, dueDivineHonor p → dueDivineHonor q → p = q) := ⟨⟨father, mother, parents.1, parents.2, different⟩, fun p q a b => (exclusive p a).trans (exclusive q b).symm⟩

end Aquinas.WhatADeedProfessesAndWhatAPenaltyShowsDisputed
