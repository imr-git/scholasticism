import Scholasticism.Lombard.InstitutionAndPrefigurationArguments
import Scholasticism.Aquinas.TheNumberOfRitesAndTheDifferencesAmongTheirEnds

namespace Aquinas.TheOrdersOfReceptionPerfectionAndNecessity

/-- III.65.2, arg. 1. Birth ordinarily precedes the baptism of a child. The objection cites 1 Corinthians 15:46 to move from priority in natural origin to priority among sacramental offices. It needs a bridge between the two orders. -/
theorem the_priority_of_generation_to_regeneration_would_put_marriage_first_if_the_order_of_origins_were_the_order_of_sacramental_offices
    {R : Type}
    (marriage baptism : R)
    (priorInNature priorInList : R → R → Prop)
    (origin : priorInNature marriage baptism)
    (transfer : ∀ x y, priorInNature x y → priorInList x y) :
    priorInList marriage baptism := transfer _ _ origin

/-- III.65.2, ad 1. Aquinas considers marriage under natural generation and under its degree of participation in spiritual life. A reversal under the two comparisons blocks the proposed transfer while preserving the temporal priority of natural generation. -/
theorem priority_as_an_office_of_nature_can_coexist_with_a_later_rank_under_the_sacramental_order
    {R : Type}
    (marriage baptism : R)
    (naturalBefore officeBefore : R → R → Prop)
    (generation : naturalBefore marriage baptism)
    (hierarchy : officeBefore baptism marriage)
    (asymmetry : ∀ x y, officeBefore x y → ¬ officeBefore y x) :
    naturalBefore marriage baptism ∧ ¬ officeBefore marriage baptism := ⟨generation,asymmetry _ _ hierarchy⟩

/-- III.65.2, arg. 2. A minister authorized by orders is an agent of sacramental acts. The objection uses this fact to give orders priority to the act executed by that agent. Priority as an agent leaves the order of personal initiation undecided. -/
theorem the_agent_is_prior_to_an_action_in_the_order_of_its_execution
    {R : Type}
    (orders rite : R)
    (suppliesAgent precedesInExercise : R → R → Prop)
    (office : suppliesAgent orders rite)
    (agency : ∀ a b, suppliesAgent a b → precedesInExercise a b) :
    precedesInExercise orders rite := agency _ _ office

/-- III.65.2, ad 2. Aquinas asks what is presupposed in the agent. The recipient is perfected before being constituted a minister for others. An ordering of formation and a later ordering of official acts therefore fit one directed sequence. -/
theorem personal_initiation_can_precede_appointment_to_perfect_others_even_where_that_office_precedes_its_exercise
    {E : Type}
    (initiation ordination ministry : E)
    (precedes : E → E → Prop)
    (formation : precedes initiation ordination)
    (office : precedes ordination ministry)
    (transitive : ∀ x y z, precedes x y → precedes y z → precedes x z) :
    precedes initiation ministry ∧ precedes ordination ministry := ⟨transitive _ _ _ formation office,office⟩

/-- III.65.2, arg. 3. The objection compares the Eucharist with nourishment and confirmation with growth. On the comparison of an efficient cause and its effect, nourishment does precede the growth it helps produce. -/
theorem nourishment_can_precede_growth_as_a_cause_of_its_production
    {E : Type}
    (nourishment growth : E)
    (helpsProduce priorAsCause : E → E → Prop)
    (analogy : helpsProduce nourishment growth)
    (causalOrder : ∀ a b, helpsProduce a b → priorAsCause a b) :
    priorAsCause nourishment growth := causalOrder _ _ analogy

/-- III.65.2, ad 3. Aquinas expressly attributes the order confirmation then Eucharist to Lombard IV.2. The two adjacent places in the enumerated list come from the Master’s paired theorem. Aquinas adds that food precedes growth when it produces growth and follows growth insofar as it sustains the mature. The distinct relations make the authors’ orders compatible. -/
theorem the_masters_order_of_confirmation_and_eucharist_can_stand_with_dionysius_under_two_uses_of_nourishment
    {R : Type}
    (baptism confirmation eucharist penance anointing orders marriage : R)
    (rites : List R)
    (priorInAcquisition priorInMaintenance : R → R → Prop)
    (enumeration : rites = [baptism, confirmation, eucharist, penance, anointing, orders, marriage])
    (distinction : confirmation ≠ eucharist)
    (nourishment : priorInAcquisition eucharist confirmation)
    (sustained : priorInMaintenance confirmation eucharist)
    (strict : ∀ a b, priorInMaintenance a b → ¬ priorInMaintenance b a) :
    (List.take 2 (List.drop 1 rites) = [confirmation, eucharist] ∧ List.take 2 (List.drop 1 rites) ≠ [eucharist, confirmation]) ∧ (priorInAcquisition eucharist confirmation ∧ ¬ priorInMaintenance eucharist confirmation) := by
  have sequence := Lombard.the_masters_list_places_confirmation_second_and_eucharist_third_among_the_seven_rites baptism confirmation eucharist penance anointing orders marriage rites enumeration distinction
  exact ⟨sequence.2,nourishment,strict _ _ sustained⟩

/-- III.65.2, arg. 4. The objection invokes the priority of a disposition to perfection. Its inference holds for a recipient for whom penance is required as that disposition. Extending the conclusion to every recipient is a different inference. -/
theorem penance_precedes_eucharistic_reception_in_the_case_for_which_it_is_a_required_preparation
    {P : Type}
    (recipient : P)
    (needsPreparation receivesPenanceFirst : P → Prop)
    (particular : needsPreparation recipient)
    (sequence : ∀ p, needsPreparation p → receivesPenanceFirst p) :
    receivesPenanceFirst recipient := sequence _ particular

/-- III.65.2, ad 4. Aquinas makes this requirement conditional on a fault. The text he cites at the end of Chronicles is the Prayer of Manasseh 8, whose address to the God of the just distinguishes those to whom penance was not assigned in that respect. -/
theorem a_recipient_without_mortal_sin_prevents_making_penance_a_universal_prerequisite_to_the_eucharist
    {P : Type}
    (recipient : P)
    (eligible needsPenance mortalFault : P → Prop)
    (disposition : eligible recipient ∧ ¬ mortalFault recipient)
    (conditional : ∀ p, needsPenance p → mortalFault p) :
    ¬ (∀ p, eligible p → needsPenance p) := fun all => disposition.2 (conditional _ (all _ disposition.1))

/-- III.65.2, arg. 5. The objection locates anointing closest to final beatitude. If proximity controlled the position of every sacrament in a single list, it would rule out a later entry. -/
theorem proximity_to_the_last_end_could_make_anointing_last_only_within_the_order_for_which_that_proximity_ranks_rites
    {R : Type}
    (anointing : R)
    (closest : R → Prop)
    (afterInList : R → R → Prop)
    (endOfLife : closest anointing)
    (globalRule : ∀ r s, closest r → ¬ afterInList s r) :
    ∀ s, ¬ afterInList s anointing := fun s => globalRule _ s endOfLife

/-- III.65.2, ad 5. Aquinas grants the proposed rationale within a restricted class. A communal office can come later in the classification without challenging the last place of anointing among the rites concerning one person’s perfection. -/
theorem being_last_among_personal_rites_is_compatible_with_a_later_communal_rite
    {R : Type}
    (anointing orders : R)
    (personal : R → Prop)
    (afterInList : R → R → Prop)
    (lastPersonal : ∀ r, personal r → ¬ afterInList r anointing)
    (communalLater : afterInList orders anointing) :
    ¬ personal orders ∧ ¬ (∀ r, ¬ afterInList r anointing) := ⟨fun h => lastPersonal _ h communalLater,fun all => all _ communalLater⟩

/-- III.65.2, s. c.. The contrary argument invokes the commonly given order. The earlier formal result gives its transitive dependency for the three rites of direct personal perfection, and the third reply supplies the rationale for more than one possible comparison. -/
theorem the_customary_sequence_preserves_the_priority_of_generation_to_the_end_through_the_intermediate_perfection
    {R : Type}
    (baptism confirmation eucharist : R)
    (beforeByNature : R → R → Prop)
    (entry : beforeByNature baptism confirmation)
    (progress : beforeByNature confirmation eucharist)
    (ordering : ∀ x y z, beforeByNature x y → beforeByNature y z → beforeByNature x z) :
    beforeByNature baptism eucharist := Aquinas.Tertia.generation_precedes_growth_and_growth_precedes_the_perfection_of_an_end R baptism confirmation eucharist beforeByNature entry progress ordering

/-- III.65.3, arg. 1. Marriage concerns the common good of the species through generation. The objection treats the Eucharist as directed solely to the recipient’s private good. The reply challenges that description of its good. -/
theorem ranking_a_common_good_above_a_private_one_yields_the_objection_only_if_the_eucharistic_good_is_exclusively_private
    {R : Type}
    (marriage eucharist : R)
    (servesCommon purelyPrivate : R → Prop)
    (outranks : R → R → Prop)
    (generation : servesCommon marriage)
    (restriction : purelyPrivate eucharist)
    (priority : ∀ x y, servesCommon x → purelyPrivate y → outranks x y) :
    outranks marriage eucharist := priority _ _ generation restriction

/-- III.65.3, ad 1. Aquinas grants that marriage concerns a common bodily good. The Eucharist contains the common spiritual good of the Church. The objection’s public versus private comparison therefore does not describe the two terms as Aquinas understands them. -/
theorem the_common_spiritual_good_contained_in_the_eucharist_excludes_classification_as_purely_private
    {R : Type}
    (marriage eucharist : R)
    (commonBodily commonSpiritual solelyPrivate : R → Prop)
    (generation : commonBodily marriage)
    (sacrament : commonSpiritual eucharist)
    (definitionGiven : ∀ r, commonSpiritual r → ¬ solelyPrivate r) :
    commonBodily marriage ∧ ¬ solelyPrivate eucharist := ⟨generation,definitionGiven _ sacrament⟩

/-- III.65.3, arg. 2. The objection compares orders and confirmation, conferred by a bishop, with the Eucharist administered by a priest. The proposed superiority needs an order-preserving map from ministerial rank to the dignity of the sacrament in every respect. -/
theorem ranking_an_office_by_the_rank_of_its_minister_requires_the_ministerial_rank_to_determine_the_rites_overall_dignity
    {R : Type}
    (confirmation eucharist : R)
    (ministerRank dignity : R → Nat)
    (ministerial : ministerRank eucharist < ministerRank confirmation)
    (transfer : ∀ a b, ministerRank a < ministerRank b → dignity a < dignity b) :
    dignity eucharist < dignity confirmation := transfer _ _ ministerial

/-- III.65.3, ad 2. Aquinas says the episcopal prerogative corresponds to appointment to special office. He describes the Eucharist as the end of offices. The assignment of ministers can therefore mark an appointing function distinct from the end it serves. -/
theorem authority_to_appoint_to_an_office_can_explain_episcopal_ministry_without_making_appointment_the_end_of_all_offices
    {R : Type}
    (orders eucharist : R)
    (appoints isEndOfOffices : R → Prop)
    (ministry : appoints orders)
    (endState : isEndOfOffices eucharist ∧ ¬ appoints eucharist) :
    (appoints orders ∧ isEndOfOffices eucharist) ∧ orders ≠ eucharist := ⟨⟨ministry,endState.1⟩,fun same => endState.2 (same ▸ ministry)⟩

/-- III.65.3, arg. 3. Baptism, confirmation and orders imprint a character while the Eucharist does not. The ranking in the objection requires every mark-imprinting rite to outrank a rite without that particular effect. -/
theorem the_surplus_effect_of_character_would_determine_the_higher_rite_only_if_effects_were_ranked_by_that_feature
    {R : Type}
    (baptism eucharist : R)
    (imprints : R → Prop)
    (outranks : R → R → Prop)
    (mark : imprints baptism)
    (eucharistic : ¬ imprints eucharist)
    (ranking : ∀ x y, imprints x → ¬ imprints y → outranks x y) :
    outranks baptism eucharist := ranking _ _ mark eucharistic

/-- III.65.3, ad 3. Character participates in Christ’s priesthood. Aquinas argues that uniting the person to Christ himself exceeds a communication of participated power. Lombard IV.8 c.1 had included the source of grace as well as increase of grace among what is received. That deduction excludes an effect-only account, providing a premise for the comparison of dignity. -/
theorem receiving_the_source_whose_priesthood_is_participated_differs_from_receiving_only_a_created_effect
    {E : Type}
    (increase christ : E)
    (received graceEffect sourceOfGrace : E → Prop)
    (increaseReceived : received increase)
    (gift : graceEffect increase)
    (communion : received christ)
    (principal : sourceOfGrace christ)
    (distinction : ∀ x, sourceOfGrace x → ¬ graceEffect x) :
    increase ≠ christ ∧ (∃ x, received x ∧ graceEffect x) ∧ ¬ (∀ x, received x → graceEffect x) := Lombard.receiving_the_source_of_grace_as_well_as_its_increase_exceeds_an_effect_only_account increase christ received graceEffect sourceOfGrace increaseReceived gift communion principal distinction

/-- III.65.3, arg. 4. The objection observes that eucharistic reception presupposes baptism. In a case of a baptized person who has yet to receive the Eucharist, the converse condition fails. This is a real priority in the order of necessity for reception. -/
theorem baptism_is_prior_as_a_condition_of_eucharistic_reception
    {P : Type}
    (initiated : P)
    (baptized receivesEucharist : P → Prop)
    (entry : ∀ p, receivesEucharist p → baptized p)
    (beforeCommunion : baptized initiated ∧ ¬ receivesEucharist initiated) :
    (∀ p, receivesEucharist p → baptized p) ∧ ¬ (∀ p, baptized p → receivesEucharist p) := ⟨entry,fun all => beforeCommunion.2 (all _ beforeCommunion.1)⟩

/-- III.65.3, ad 4. The reply grants the primacy of baptism by necessity and distinguishes this from unqualified primacy. The determination’s result about baptism and Eucharist identifies the direction of reception and the direction to an end under separate relations. -/
theorem the_prior_rite_in_necessity_of_reception_can_remain_ordered_to_the_later_rite_as_end
    {R : Type}
    (baptism eucharist : R)
    (orderedTo before : R → R → Prop)
    (purpose : orderedTo baptism eucharist)
    (initiation : before baptism eucharist)
    (strict : ∀ x y, before x y → ¬ before y x) :
    orderedTo baptism eucharist ∧ ¬ before eucharist baptism := Aquinas.Tertia.the_highest_sacrament_as_end_need_not_be_the_first_in_reception R baptism eucharist orderedTo before purpose initiation strict

/-- III.65.3, s. c.. Dionysius calls the Eucharist necessary to hierarchic completion. On this understanding one who attains the completion has consequently been ordered to eucharistic communion. The inference by itself addresses primacy under the aspect of end. -/
theorem the_dionysian_description_of_eucharistic_completion_relates_a_hierarchical_perfection_to_its_end
    {P : Type}
    (person : P)
    (completed orderedToEucharist : P → Prop)
    (perfection : completed person)
    (dionysius : ∀ p, completed p → orderedToEucharist p) :
    ∃ p, completed p ∧ orderedToEucharist p := ⟨person,perfection,dionysius _ perfection⟩

/-- III.65.4, arg. 1. God does nothing in vain. The objection divides every means into indispensable and superfluous, overlooking a means to attain the end more fittingly. Its conclusion requires the exhaustive division. -/
theorem denial_of_superfluity_implies_strict_necessity_only_if_no_fitting_aid_lies_between_them
    {R : Type}
    (strictNeed superfluous : R → Prop)
    (purpose : ∀ r, ¬ superfluous r)
    (division : ∀ r, strictNeed r ∨ superfluous r) :
    ∀ r, strictNeed r := fun r => (division r).elim id (fun h => (purpose r h).elim)

/-- III.65.4, ad 1. Aquinas distinguishes food necessary to life from a horse needed for a more fitting journey. The latter, in a case where one can also reach the destination otherwise, supplies a counterexample to the objection’s exhaustive opposition. -/
theorem a_means_that_improves_the_journey_can_have_a_purpose_although_the_destination_is_attainable_without_it
    {M : Type}
    (aid : M)
    (improves indispensable superfluous : M → Prop)
    (journey : improves aid ∧ ¬ indispensable aid)
    (useful : ∀ m, improves m → ¬ superfluous m) :
    (¬ indispensable aid ∧ ¬ superfluous aid) ∧ ¬ (∀ m, indispensable m ∨ superfluous m) := by
  have purpose := useful _ journey.1
  exact ⟨⟨journey.2,purpose⟩,fun all => (all aid).elim journey.2 purpose⟩

/-- III.65.4, arg. 2. The objection compares the necessity language of John 3 and 6. If the eating in John 6 were identified without qualification with the outward reception, that reading would transfer the condition on life to the outward act. -/
theorem reading_john_six_as_requiring_outward_reception_in_every_case_would_make_that_act_necessary_to_life
    {P : Type}
    (lives eats receivesOutwardly : P → Prop)
    (john : ∀ p, lives p → eats p)
    (singleSense : ∀ p, eats p → receivesOutwardly p) :
    ∀ p, lives p → receivesOutwardly p := fun p h => singleSense p (john p h)

/-- III.65.4, ad 2. Aquinas adopts Augustine’s spiritual reading. In a case in which the benefit is attained without actual eucharistic reception, a necessary relation to spiritual eating can stand while the stronger rule about the outward act fails. -/
theorem the_spiritual_reading_of_john_six_allows_the_condition_on_life_to_hold_without_every_person_having_received_outwardly
    {P : Type}
    (child : P)
    (lives eatsSpiritually receivesOutwardly : P → Prop)
    (john : ∀ p, lives p → eatsSpiritually p)
    (infant : lives child ∧ ¬ receivesOutwardly child) :
    eatsSpiritually child ∧ ¬ (∀ p, lives p → receivesOutwardly p) := ⟨john _ infant.1,fun all => infant.2 (all _ infant.1)⟩

/-- III.65.4, arg. 3. The objection compares baptism excluded by necessity with contempt for any sacrament. If every omission counted as contempt, the universal bar on contempt would cover all omissions. This extra conditional is what the reply examines. -/
theorem the_common_incompatibility_of_contempt_with_salvation_sets_a_condition_on_contempt_rather_than_on_every_omission
    {P R : Type}
    (omits despises : P → R → Prop)
    (saved : P → Prop)
    (contempt : ∀ p r, despises p r → ¬ saved p)
    (identification : ∀ p r, omits p r → despises p r) :
    ∀ p r, omits p r → ¬ saved p := fun p r h => contempt p r (identification p r h)

/-- III.65.4, ad 3. Aquinas considers one who neither seeks orders nor contracts marriage. The absence of an individually binding reception gives a case of nonreception without contempt, while the general ruling on actual contempt is preserved. -/
theorem omitting_orders_or_marriage_when_not_called_to_it_fails_to_satisfy_the_definition_of_contempt
    {P R : Type}
    (person : P)
    (orders : R)
    (omits despises : P → R → Prop)
    (saved : P → Prop)
    (caseGiven : omits person orders ∧ ¬ despises person orders)
    (contempt : ∀ p r, despises p r → ¬ saved p) :
    (∀ p r, despises p r → ¬ saved p) ∧ ¬ (∀ p r, omits p r → despises p r) := ⟨contempt,fun all => caseGiven.2 (all _ _ caseGiven.1)⟩

/-- III.65.4, s. c.. The counterauthority supplies the child as a witness. This bears on necessity for each individual, distinct from the need for a ministry in the Church as a whole. -/
theorem a_baptized_child_who_attains_salvation_without_the_other_rites_refutes_their_universal_individual_necessity
    {P : Type}
    (child : P)
    (saved baptized ordained : P → Prop)
    (caseGiven : saved child ∧ baptized child ∧ ¬ ordained child) :
    (saved child ∧ baptized child) ∧ ¬ (∀ p, saved p → ordained p) := ⟨⟨caseGiven.1,caseGiven.2.1⟩,fun all => caseGiven.2.2 (all _ caseGiven.1)⟩

end Aquinas.TheOrdersOfReceptionPerfectionAndNecessity
