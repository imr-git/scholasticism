import Scholasticism.Aquinas.SacredPlacesTheSuitabilityOfMaterialsAndTheFormOfTheRite

namespace Aquinas.TheWordsOfTheAssemblyAndTheWordsOfConsecration

/-- III.83.4, arg. 1. The objection passes from the sufficiency of Christ’s words in consecration to exclusivity of those words in the entire celebration. The transfer rests on a claim about the scope of the rite. -/
theorem ambroses_exclusive_claim_for_the_words_that_consecrate_only_excludes_other_liturgical_words_if_the_rite_contains_nothing_besides_consecration
    {W : Type}
    (prayer : W)
    (wordsOfChrist consecratory belongs : W → Prop)
    (other : ¬ wordsOfChrist prayer)
    (form : ∀ w, consecratory w → wordsOfChrist w)
    (scope : ∀ w, belongs w → consecratory w) :
    ¬ belongs prayer := fun h => other (form _ (scope _ h))

/-- III.83.4, ad 1. The reply assigns the other words to preparing those who receive. That distinct function accounts for a word belonging to the larger rite. -/
theorem a_preparatory_prayer_can_belong_to_the_celebration_without_belonging_to_its_consecrating_words
    {W : Type}
    (prayer : W)
    (prepares belongs consecratory : W → Prop)
    (functionOfPrayer : prepares prayer)
    (included : ∀ w, prepares w → belongs w)
    (differentFunction : ¬ consecratory prayer) :
    (belongs prayer ∧ ¬ consecratory prayer) ∧ ¬ (∀ w, belongs w → consecratory w) := by
  have h := included _ functionOfPrayer
  exact ⟨⟨h,differentFunction⟩,fun all => differentFunction (all _ h)⟩

/-- III.83.4, arg. 2. The objection identifies a missing report of the raised eyes and a difference in the wording of the invitation to eat. For the gesture, the objection needs exhaustiveness of the evangelical reports. -/
theorem an_unreported_gesture_would_be_excluded_from_the_liturgical_narrative_if_the_gospels_were_an_exhaustive_record
    {G : Type}
    (eyesRaised : G)
    (written occurred fittingToReport : G → Prop)
    (silence : ¬ written eyesRaised)
    (exhaustive : ∀ g, occurred g → written g)
    (truth : ∀ g, fittingToReport g → occurred g) :
    ¬ fittingToReport eyesRaised := fun h => silence (exhaustive _ (truth _ h))

/-- III.83.4, ad 2. John 21 removes an exhaustiveness presumption. For this particular gesture Aquinas appeals to apostolic tradition and adduces Lazarus and John 17 as comparisons. The general incompleteness of the Gospels alone does not name the missing deed. -/
theorem the_received_account_of_the_raised_eyes_can_be_warranted_under_the_tradition_premise_even_without_an_express_gospel_report_of_the_supper_gesture
    {G : Type}
    (gesture : G)
    (used received written warranted : G → Prop)
    (liturgy : used gesture)
    (tradition : received gesture)
    (silence : ¬ written gesture)
    (warrant : ∀ g, used g → received g → warranted g) :
    (warranted gesture ∧ ¬ written gesture) ∧ ¬ (∀ g, warranted g → written g) := by
  have h := Aquinas.TheChaliceTheCovenantAndItsWitnesses.the_churchs_received_liturgical_use_supports_the_formula_given_the_articles_premise_of_apostolic_instruction gesture used received warranted liturgy tradition warrant
  exact ⟨⟨h,silence⟩,fun all => silence (all _ h)⟩

/-- III.83.4, arg. 3. The objection argues from other sacraments ordered to the faithful’s salvation yet lacking this common prayer to the removal of the Eucharistic prayer for living and dead. -/
theorem the_other_sacraments_would_fix_the_same_rule_for_common_intercession_if_shared_destination_fixed_every_liturgical_element
    {R : Type}
    (other eucharist : R)
    (orderedToSalvation intercedesForAll : R → Prop)
    (ends : orderedToSalvation other ∧ orderedToSalvation eucharist)
    (difference : ¬ intercedesForAll other)
    (parity : ∀ a b, orderedToSalvation a → orderedToSalvation b → (intercedesForAll a ↔ intercedesForAll b)) :
    ¬ intercedesForAll eucharist := fun h => difference ((parity _ _ ends.1 ends.2).mpr h)

/-- III.83.4, ad 3. Aquinas invokes the sign of the whole Church’s unity. The scope of the prayer can therefore exceed the circle of actual communicants, as the earlier treatment of the chalice words already distinguished. -/
theorem the_common_intercession_can_extend_to_one_for_whom_the_offering_is_made_who_is_absent_from_communion
    {P : Type}
    (present absent : P)
    (receives offeredFor : P → Prop)
    (participant : receives present)
    (included : offeredFor present)
    (additional : offeredFor absent ∧ ¬ receives absent) :
    (∃ p, receives p ∧ offeredFor p) ∧ ¬ (∀ p, offeredFor p → receives p) := Aquinas.TheChaliceTheCovenantAndItsWitnesses.persons_for_whom_the_rite_is_offered_can_include_a_person_other_than_those_now_receiving present absent receives offeredFor participant included additional

/-- III.83.4, arg. 4. The fourth objection compares the suitability of the apostolic and Gospel readings by reference to baptism’s distinctive title. The inference requires all such teaching to have one audience and occasion. -/
theorem baptisms_title_as_sacrament_of_faith_would_exclude_eucharistic_instruction_if_all_instruction_belonged_exclusively_to_initiation
    {A : Type}
    (assembly : A)
    (alreadyInitiated needsInitiation fitsInstruction : A → Prop)
    (baptized : alreadyInitiated assembly)
    (distinction : ∀ a, alreadyInitiated a → ¬ needsInitiation a)
    (exclusive : ∀ a, fitsInstruction a → needsInitiation a) :
    ¬ fitsInstruction assembly := fun h => distinction _ baptized (exclusive _ h)

/-- III.83.4, ad 4. Aquinas contrasts initial instruction with continuing instruction of the faithful. The canon permits a wider audience for hearing the word, including those presently outside the faith. -/
theorem a_catechumen_can_share_in_hearing_instruction_before_being_admitted_to_eucharistic_communion
    {P : Type}
    (catechumen : P)
    (mayHear instructed mayReceive initiated : P → Prop)
    (admission : mayHear catechumen)
    (audience : ∀ p, mayHear p → instructed p)
    (awaits : ¬ initiated catechumen)
    (communion : ∀ p, mayReceive p → initiated p) :
    (instructed catechumen ∧ ¬ mayReceive catechumen) ∧ ¬ (∀ p, mayHear p → mayReceive p) := by
  have no : ¬ mayReceive catechumen := fun h => awaits (communion _ h)
  exact ⟨⟨audience _ admission,no⟩,fun all => no (all _ admission)⟩

/-- III.83.4, arg. 5. The objection compares the lifting of hearts in the preface with simpler preparations in other rites. A common requirement of devotion by itself gives no identity of preparation. -/
theorem requiring_devotion_in_each_sacrament_would_require_the_same_admonition_only_if_that_common_condition_fixed_the_mode_of_preparation
    {R : Type}
    (first second : R)
    (requiresDevotion usesPreface : R → Prop)
    (need : requiresDevotion first ∧ requiresDevotion second)
    (practice : usesPreface first ∧ ¬ usesPreface second) :
    ¬ (∀ a b, requiresDevotion a → requiresDevotion b → (usesPreface a ↔ usesPreface b)) := fun h => practice.2 ((h _ _ need.1 need.2).mp practice.1)

/-- III.83.4, ad 5. Aquinas distinguishes the audience on whose behalf the offering is made from recipients alone. Cyprian explains the exchange in the preface as a summons to mental attention, a summons that a distracted person could utter. -/
theorem cyprians_public_response_reminds_the_whole_people_to_direct_attention_to_god_without_guaranteeing_what_is_in_each_heart
    {P : Type}
    (distracted : P)
    (answers summoned attentive : P → Prop)
    (voice : answers distracted)
    (summons : ∀ p, answers p → summoned p)
    (inward : ¬ attentive distracted) :
    (summoned distracted ∧ ¬ attentive distracted) ∧ ¬ (∀ p, answers p → attentive p) := ⟨⟨summons _ voice,inward⟩,fun all => inward (all _ voice)⟩

/-- III.83.4, arg. 6. The objection assigns all the words of the liturgy to its minister. The transfer requires treating each part spoken by the assembly as an exercise of his proper power. -/
theorem the_priests_sole_power_of_consecration_would_make_him_the_sole_speaker_only_if_every_utterance_were_a_priestly_consecratory_act
    {W : Type}
    (chant : W)
    (liturgical reservedToPriest spokenByPriest : W → Prop)
    (part : liturgical chant)
    (extension : ∀ w, liturgical w → reservedToPriest w)
    (office : ∀ w, reservedToPriest w → spokenByPriest w) :
    spokenByPriest chant := office _ (extension _ part)

/-- III.83.4, ad 6. The priest intones the Creed to signify faith received by revelation. The choir continues it as the people’s profession. In the offering his own office has a different part, while common prayer invites the assent Amen. -/
theorem the_priest_can_begin_a_profession_that_the_people_complete_while_his_own_offering_has_a_different_distribution_of_speakers
    {W : Type}
    (creed offering : W)
    (priestBegins peopleContinue priestAlone : W → Prop)
    (intonation : priestBegins creed)
    (profession : peopleContinue creed)
    (ownAct : priestAlone offering)
    (meaning : ∀ w, priestAlone w → ¬ peopleContinue w) :
    (priestBegins creed ∧ peopleContinue creed) ∧ ¬ peopleContinue offering ∧ creed ≠ offering := by
  have no := meaning _ ownAct
  exact ⟨⟨intonation,profession⟩,no,fun eq => no (eq ▸ profession)⟩

/-- III.83.4, arg. 7. The objector takes Quam oblationem as a request to complete the consecration and assumes such a petition requires doubt about the effect of the words. -/
theorem asking_for_a_certain_effect_would_be_superfluous_only_if_a_petition_required_uncertainty_about_that_very_effect
    {E : Type}
    (effect : E)
    (certain appropriatePetition : E → Prop)
    (assurance : certain effect)
    (doubt : ∀ e, appropriatePetition e → ¬ certain e) :
    ¬ appropriatePetition effect := fun h => doubt _ h assurance

/-- III.83.4, ad 7. Aquinas gives several replies, including Christ praying for his glorification. His preferred interpretation takes the five epithets of the offering to concern benefits for those praying. The model distinguishes the objects of assurance and petition. -/
theorem certainty_about_consecration_and_petition_for_its_fruit_can_stand_together_when_the_words_for_us_restrict_the_request
    {E : Type}
    (change benefit : E)
    (certain soughtAsFruit : E → Prop)
    (assurance : certain change)
    (petition : soughtAsFruit benefit)
    (scope : ¬ soughtAsFruit change) :
    (certain change ∧ soughtAsFruit benefit) ∧ benefit ≠ change ∧ ¬ (∀ e, certain e → soughtAsFruit e) := ⟨⟨assurance,petition⟩,fun eq => scope (eq ▸ petition),fun h => scope (h _ assurance)⟩

/-- III.83.4, arg. 8. The objector treats the measure of acceptance invoked in the petition as intrinsic dignity, setting the ancient oblations against the sacrifice of the New Law. -/
theorem a_request_for_comparison_with_the_older_sacrifices_seems_inappropriate_if_it_compares_the_intrinsic_excellence_of_the_gifts
    {R : Type}
    (new ancient : R)
    (moreExcellent : R → R → Prop)
    (asksForEqualWorth : R → R → Prop)
    (rank : moreExcellent new ancient)
    (meaning : ∀ x y, asksForEqualWorth x y → ¬ moreExcellent x y) :
    ¬ asksForEqualWorth new ancient := fun h => meaning _ _ h rank

/-- III.83.4, ad 8. Abel, Abraham and Melchizedek enter the petition under the devotion in which their offerings pleased God. Their gifts’ intrinsic rank is a different measure from the acceptance that may be shared through like devotion. -/
theorem the_ancient_offerers_devotion_can_be_the_standard_of_petition_despite_inequality_in_the_intrinsic_worth_of_the_offerings
    {R : Type}
    (later earlier : R)
    (intrinsicallyHigher : R → R → Prop)
    (offeredDevoutly acceptableOnThatGround : R → Prop)
    (rank : intrinsicallyHigher later earlier)
    (earlierDevotion : offeredDevoutly earlier)
    (desiredDevotion : offeredDevoutly later)
    (acceptance : ∀ r, offeredDevoutly r → acceptableOnThatGround r)
    (strict : ∀ r, ¬ intrinsicallyHigher r r) :
    (acceptableOnThatGround earlier ∧ acceptableOnThatGround later) ∧ later ≠ earlier := ⟨⟨acceptance _ earlierDevotion,acceptance _ desiredDevotion⟩,fun eq => strict _ (eq ▸ rank)⟩

/-- III.83.4, arg. 9. The objection reads the requested carrying as local movement of the consecrated body. Aquinas has denied that bodily travel causes the beginning or cessation of its sacramental presence. -/
theorem the_supplication_to_carry_these_things_heavenward_is_incompatible_with_the_account_of_presence_if_it_demands_local_transport_of_the_body
    {O : Type}
    (body : O)
    (transported literalPetition : O → Prop)
    (presence : ¬ transported body)
    (literal : ∀ x, literalPetition x → transported x) :
    ¬ literalPetition body := fun h => presence (literal _ h)

/-- III.83.4, ad 9. Aquinas offers two readings of the messenger. Revelation 8 supports an angel presenting petitions and Christ as messenger unites the mystical body to the Father. A reading under either description can fulfill the figurative request without transport of the visible species. -/
theorem presentation_of_the_peoples_petitions_and_union_of_the_mystical_body_give_the_angelic_language_a_subject_other_than_transport_of_the_species
    {R : Type}
    (assisting christological : R)
    (presentsPetitions joinsMembers fulfillsRequest transportsSpecies : R → Prop)
    (angel : presentsPetitions assisting)
    (mediator : joinsMembers christological)
    (prayers : ∀ r, presentsPetitions r → fulfillsRequest r)
    (union : ∀ r, joinsMembers r → fulfillsRequest r)
    (place : ¬ transportsSpecies assisting) :
    (fulfillsRequest assisting ∧ fulfillsRequest christological) ∧ ¬ (∀ r, fulfillsRequest r → transportsSpecies r) := by
  have h := prayers _ angel
  exact ⟨⟨h,union _ mediator⟩,fun all => place (all _ h)⟩

/-- III.83.4, s. c.. The canon witnesses written accounts of the celebration. Aquinas invokes their authority for the fitting order of its words. Trullo canon 32 appeals to the same names for a more particular point about the chalice. -/
theorem appeal_to_james_and_basil_can_warrant_a_written_liturgy_with_more_words_than_the_consecrating_formula
    {R : Type}
    (rite : R)
    (transmitted approved manyWords allowed : R → Prop)
    (tradition : transmitted rite)
    (authority : approved rite)
    (content : manyWords rite)
    (warrant : ∀ r, transmitted r → approved r → allowed r) :
    (allowed rite ∧ manyWords rite) ∧ ¬ (∀ r, allowed r → ¬ manyWords r) := by
  have h := warrant _ tradition authority
  exact ⟨⟨h,content⟩,fun all => all _ h content⟩

/-- III.83.4, co.. Aquinas groups the celebration by its purposes, then distinguishes offering as sacrifice, consecration of what was offered and receiving what was consecrated. The formal argument composes the order of the principal stages. -/
theorem preparation_instruction_oblation_consecration_communion_and_thanksgiving_follow_one_order_with_different_purposes
    (preparation instruction oblation consecration reception thanksgiving : Nat)
    (prepare : preparation < instruction)
    (teach : instruction < oblation)
    (offer : oblation < consecration)
    (change : consecration < reception)
    (giveThanks : reception < thanksgiving) :
    (preparation < oblation ∧ instruction < thanksgiving) ∧ oblation < reception ∧ consecration < thanksgiving := by
  have afterOffering := Nat.lt_trans offer change
  have beforeThanks := Nat.lt_trans change giveThanks
  have outer := Aquinas.Tertia.preparation_and_instruction_precede_the_celebration_in_the_order_of_the_rite preparation instruction oblation thanksgiving prepare teach (Nat.lt_trans offer beforeThanks)
  exact ⟨outer,afterOffering,beforeThanks⟩

end Aquinas.TheWordsOfTheAssemblyAndTheWordsOfConsecration
