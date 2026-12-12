import Scholasticism.Aquinas.TheSubjectOfFractionAndTheIdentityOfTheMixedWine

namespace Aquinas.TheSpeakerTheThanksgivingAndThePresentIndicative

/-- III.78.1, arg. 1. Matthew names the blessing before quoting the saying. The objection treats the sequence of narration as sufficient to place the entire utterance after the effective blessing. -/
theorem the_narrative_order_excludes_the_words_as_the_form_only_if_blessing_was_complete_before_their_utterance
    {E : Type}
    (words blessing : E)
    (laterThan realizes : E → E → Prop)
    (chronology : laterThan words blessing)
    (exclusion : ∀ x y, laterThan x y → ¬ realizes x y) :
    ¬ realizes words blessing := exclusion _ _ chronology

/-- III.78.1, ad 1. Aquinas distinguishes a possible historical conjecture in Innocent, the thesis of unknown words, repetition in secret, and reconstructions of Gospel narrative order. His grammatical solution allows one utterance to accompany a sequence of blessing, breaking and giving. -/
theorem a_participle_attached_to_a_sequence_can_accompany_the_blessing_without_requiring_a_second_secret_utterance
    {E : Type}
    (speech blessing giving : E)
    (accompanies : E → E → Prop)
    (withinSeries : E → Prop)
    (stages : withinSeries blessing ∧ withinSeries giving)
    (scope : ∀ e, withinSeries e → accompanies speech e)
    (distinctStages : blessing ≠ giving) :
    (accompanies speech blessing ∧ accompanies speech giving) ∧ ¬ (∀ e, accompanies speech e → e = giving) := ⟨⟨scope _ stages.1,scope _ stages.2⟩,fun h => distinctStages (h _ (scope _ stages.1))⟩

/-- III.78.1, arg. 2. The homily transmitted under Eusebius includes the invitation along with the institution words. The objection assumes that all the cited words are essential to the first completion of the gift. -/
theorem a_quotation_including_the_command_to_eat_proves_it_constitutive_only_if_the_whole_quotation_is_the_minimal_form
    {U : Type}
    (command : U)
    (quoted essential : U → Prop)
    (testimony : quoted command)
    (exhaustive : ∀ x, quoted x → essential x) :
    essential command := exhaustive _ testimony

/-- III.78.1, ad 2. Aquinas distinguishes the completion of the consecrated gift from its actual use. The homily can describe both stages in one utterance. -/
theorem a_command_to_use_the_consecrated_gift_can_belong_to_its_second_perfection_while_presupposing_its_first
    {E : Type}
    (command : E)
    (ordersUse speaksOfGift requiredForConsecration : E → Prop)
    (commandGiven : ordersUse command)
    (wholeRite : ∀ x, ordersUse x → speaksOfGift x)
    (priorGift : ∀ x, ordersUse x → ¬ requiredForConsecration x) :
    speaksOfGift command ∧ ¬ (∀ x, speaksOfGift x → requiredForConsecration x) := ⟨wholeRite _ commandGiven,fun h => priorGift _ commandGiven (h _ (wholeRite _ commandGiven))⟩

/-- III.78.1, arg. 3. The objection applies the baptismal mention of the minister to every sacramental form, including one where the substantial change is ascribed to God. -/
theorem the_baptismal_wording_imposes_an_explicit_ministerial_agent_only_if_all_sacramental_utterances_name_the_same_kind_of_act
    {U : Type}
    (form : U)
    (sacramental namesMinister : U → Prop)
    (formGiven : sacramental form)
    (uniformity : ∀ x, sacramental x → namesMinister x) :
    namesMinister form := uniformity _ formGiven

/-- III.78.1, ad 3. The baptismal action upon the recipient belongs to the rite. In the Eucharist the article assigns the act effecting conversion directly to divine power. This difference defeats an inference from sameness of rites in respect of the external act. -/
theorem the_presence_of_a_ministerial_act_of_application_in_baptism_distinguishes_it_from_the_conversion_signified_in_the_eucharist
    {R : Type}
    (baptism eucharist : R)
    (hasEssentialApplication : R → Prop)
    (washing : hasEssentialApplication baptism)
    (consecration : ¬ hasEssentialApplication eucharist) :
    baptism ≠ eucharist ∧ ¬ (∀ x y, hasEssentialApplication x → hasEssentialApplication y) := ⟨fun h => consecration (h ▸ washing),fun h => consecration (h _ _ washing)⟩

/-- III.78.1, arg. 4. The objection supposes that omission of the surrounding canon makes the possessive name the priest. Conversion into the priest’s body would then be the alleged effect. -/
theorem the_objection_about_an_isolated_utterance_requires_identifying_the_person_referred_to_with_the_minister_physically_speaking
    {P : Type}
    (priest christ indicated : P)
    (effectOn : P → Prop)
    (interpretation : indicated = priest)
    (distinction : priest ≠ christ)
    (referent : ∀ p, effectOn p → p = indicated) :
    ¬ effectOn christ := fun h => distinction ((referent _ h).trans interpretation).symm

/-- III.78.1, ad 4. Aquinas appeals to differing church customs and distinguishes validity from the culpability of disregarding the rite. The present reading assumes the intention to consecrate and represents why a valid instance can still be illicit. -/
theorem variation_in_the_surrounding_rites_can_coexist_with_a_common_form_and_with_an_obligation_to_observe_each_received_rite
    {R : Type}
    (omitted : R)
    (hasForm hasIntention respectsRite valid licit : R → Prop)
    (formGiven : hasForm omitted ∧ hasIntention omitted)
    (omission : ¬ respectsRite omitted)
    (efficacy : ∀ x, hasForm x → hasIntention x → valid x)
    (duty : ∀ x, licit x → respectsRite x) :
    (valid omitted ∧ ¬ licit omitted) ∧ ¬ (∀ x, valid x → licit x) := by
  have done := efficacy _ formGiven.1 formGiven.2
  have blame := fun h => omission (duty _ h)
  exact ⟨⟨done,blame⟩,fun h => blame (h _ done)⟩

/-- III.78.1, s. c.. The same Ambrosian words on prayer for the people and rulers are quoted at Lombard IV.8. The grammatical setting in the liturgy does not give all its prayers the consecratory function. -/
theorem ambroses_contrast_between_intercession_and_christs_words_distinguishes_parts_of_the_liturgy_with_different_functions
    {U : Type}
    (institution intercession : U)
    (inRite consecratory : U → Prop)
    (formGiven : consecratory institution)
    (petition : inRite intercession)
    (differentWork : ¬ consecratory intercession) :
    institution ≠ intercession ∧ ¬ (∀ x, inRite x → consecratory x) := Lombard.a_prayer_in_the_liturgy_need_not_be_an_instituting_word_of_consecration institution intercession inRite consecratory formGiven petition differentWork

/-- III.78.1, co.. Aquinas distinguishes the physical act of the minister from the person from whose standpoint the form is spoken. This accounts for the referent of the possessive in the institution words. -/
theorem the_one_who_utters_the_words_and_the_person_in_whose_name_they_are_uttered_can_differ
    {U P : Type}
    (saying : U)
    (minister christ : P)
    (voices speaksAs : U → P)
    (possessive : U → P)
    (utterance : voices saying = minister)
    (representation : speaksAs saying = christ)
    (grammar : ∀ u, possessive u = speaksAs u)
    (distinction : minister ≠ christ) :
    (voices saying = minister ∧ possessive saying = christ) ∧ voices saying ≠ possessive saying := by
  have referent := (grammar saying).trans representation
  exact ⟨⟨utterance,referent⟩,fun h => distinction (utterance.symm.trans (h.trans referent))⟩

/-- III.78.2, arg. 1. The objection reads conversion under the aspect of becoming and requires the wording to signify that aspect. The determination instead places the result at the instant of completion. -/
theorem an_expression_of_becoming_would_be_preferable_if_the_intended_effect_were_a_change_still_in_progress
    {W : Type}
    (becomes isWord : W)
    (expressesProcess : W → Prop)
    (processWord : expressesProcess becomes)
    (resultWord : ¬ expressesProcess isWord) :
    becomes ≠ isWord ∧ ¬ (∀ w, w = isWord → expressesProcess w) := ⟨fun h => resultWord (h ▸ processWord),fun h => resultWord (h _ rfl)⟩

/-- III.78.2, ad 1. Aquinas makes the completed effect the purpose of the rite. Differences in the aspect signified therefore matter even when a verb of becoming could describe the change under another respect. -/
theorem selecting_the_form_for_the_completed_effect_can_select_the_indicative_over_a_word_for_the_ongoing_process
    {W : Type}
    (present process : W)
    (expressesEnd fit : W → Prop)
    (aspects : expressesEnd present ∧ ¬ expressesEnd process)
    (selection : ∀ w, fit w ↔ expressesEnd w) :
    fit present ∧ ¬ fit process := ⟨(selection _).2 aspects.1,fun h => aspects.2 ((selection _).1 h)⟩

/-- III.78.2, arg. 2. The objection transfers the imperative of Genesis to the institution because both are works of the Word. The reply distinguishes ways in which the word is efficacious. -/
theorem the_imperative_of_creation_would_govern_the_rite_if_the_same_divine_word_required_the_same_grammatical_mood_in_every_action
    {A M : Type}
    (creation rite : A)
    (mood : A → M)
    (imperative : M)
    (sameWord : A → A → Prop)
    (unity : sameWord creation rite)
    (genesis : mood creation = imperative)
    (uniformity : ∀ x y, sameWord x y → mood x = mood y) :
    mood rite = imperative := (uniformity _ _ unity).symm.trans genesis

/-- III.78.2, ad 2. Genesis 1 expresses command. The institution signifies the accomplished effect sacramentally. Different moods in these applications do not imply different ultimate power. -/
theorem divine_efficacy_common_to_creation_and_consecration_need_not_impose_one_grammatical_mood
    {A M : Type}
    (creation rite : A)
    (divine : A → Prop)
    (mood : A → M)
    (imperative indicative : M)
    (works : divine creation ∧ divine rite)
    (grammar : mood creation = imperative ∧ mood rite = indicative)
    (distinction : imperative ≠ indicative) :
    ¬ (∀ x y, divine x → divine y → mood x = mood y) := fun h => distinction (grammar.1.symm.trans ((h _ _ works.1 works.2).trans grammar.2))

/-- III.78.2, arg. 3. The objection argues from determinate prior bread and the determinate body to a symmetrical naming of both. The reply distinguishes their continued substantial existence at the final instant. -/
theorem equally_determinate_prior_and_final_terms_require_two_substantial_names_only_if_determinate_terms_are_signified_in_the_same_way
    {E : Type}
    (bread body : E)
    (determinate namedSubstantially : E → Prop)
    (givenTerms : determinate bread ∧ determinate body)
    (bodyName : namedSubstantially body)
    (symmetry : ∀ x y, determinate x → determinate y → namedSubstantially y → namedSubstantially x) :
    namedSubstantially bread := symmetry _ _ givenTerms.1 givenTerms.2 bodyName

/-- III.78.2, ad 3. The former substance ceases at the completed change, while the term reached has its own nature. Consequently the demonstrative can designate the sensible bearer without predicating surviving bread. -/
theorem the_prior_term_and_the_final_term_can_be_equally_determinate_while_only_the_final_substance_remains
    {E : Type}
    (bread body : E)
    (determinate substantialAtEnd : E → Prop)
    (terms : determinate bread ∧ determinate body)
    (ending : ¬ substantialAtEnd bread ∧ substantialAtEnd body) :
    (determinate bread ∧ determinate body) ∧ ¬ (∀ x y, determinate x → determinate y → (substantialAtEnd x ↔ substantialAtEnd y)) := ⟨terms,fun h => ending.1 ((h _ _ terms.1 terms.2).2 ending.2)⟩

/-- III.78.2, arg. 4. The objection asks for an express name for Christ as it has a name for the body. It assumes that determination of a person requires a proper name in the utterance. -/
theorem requiring_a_proper_name_for_every_determinate_person_would_make_a_possessive_insufficient
    {W : Type}
    (phrase : W)
    (fixesPerson containsProperName : W → Prop)
    (wording : ¬ containsProperName phrase)
    (necessity : ∀ w, fixesPerson w → containsProperName w) :
    ¬ fixesPerson phrase := fun h => wording (necessity _ h)

/-- III.78.2, ad 4. The first article distinguished the speaker from the represented person. The first-person possessive already indicates the latter. Thus naming the priest as producer of the sound does not change the referent. -/
theorem the_first_person_possessive_can_identify_christ_by_the_person_represented_in_the_speaking
    {U P : Type}
    (saying : U)
    (priest christ : P)
    (voices represents possessive : U → P)
    (voicing : voices saying = priest)
    (representation : represents saying = christ)
    (grammar : ∀ u, possessive u = represents u)
    (persons : priest ≠ christ) :
    (voices saying = priest ∧ possessive saying = christ) ∧ voices saying ≠ possessive saying := the_one_who_utters_the_words_and_the_person_in_whose_name_they_are_uttered_can_differ saying priest christ voices represents possessive voicing representation grammar persons

/-- III.78.2, arg. 5. The objection treats the addition of the conjunction enim as improper because it does not belong to the substance of the form. -/
theorem the_conjunction_would_be_out_of_place_if_every_liturgical_word_in_the_formula_had_to_be_constitutive
    {U : Type}
    (conjunction : U)
    (inUse essential fitting : U → Prop)
    (received : inUse conjunction)
    (surplus : ¬ essential conjunction)
    (necessity : ∀ u, inUse u → fitting u → essential u) :
    ¬ fitting conjunction := fun h => surplus (necessity _ received h)

/-- III.78.2, ad 5. Aquinas attributes the Roman use of enim to a tradition from Peter and assigns it a connective function. The model distinguishes liturgical office and constitutive necessity without proving the historical transmission. -/
theorem a_conjunction_can_link_the_words_with_the_preceding_narrative_without_belonging_to_the_constitutive_form
    {U : Type}
    (conjunction : U)
    (connects usedInRite essential : U → Prop)
    (link : connects conjunction)
    (customary : ∀ u, connects u → usedInRite u)
    (outside : ¬ essential conjunction) :
    usedInRite conjunction ∧ ¬ (∀ u, usedInRite u → essential u) := ⟨customary _ link,fun h => outside (h _ (customary _ link))⟩

/-- III.78.2, s. c.. The counterauthority appeals to Matthew 26. A judgment about appropriate wording requires an inference from Christ’s own reported use. -/
theorem matthews_report_supports_the_fittingness_of_the_formula_under_the_premise_that_christs_instituting_use_is_normative
    {W : Type}
    (saying : W)
    (usedInInstitution fitting : W → Prop)
    (matthew : usedInInstitution saying)
    (norm : ∀ w, usedInInstitution w → fitting w) :
    ∃ w, usedInInstitution w ∧ fitting w := ⟨saying,matthew,norm _ matthew⟩

/-- III.78.2, co.. Aquinas offers the form of a house in the builder’s mind as an analogy for representing the resulting body by an indicative. The analogy selects the aspect expressed and does not supply sacramental efficacy. -/
theorem orientation_to_a_finished_artifact_explains_why_a_form_can_represent_the_built_house_before_its_building_as_a_process
    {E : Type}
    (house construction : E)
    (intended representedFirst : E → Prop)
    (design : intended house ∧ ¬ intended construction)
    (criterion : ∀ x, representedFirst x ↔ intended x) :
    representedFirst house ∧ ¬ representedFirst construction := ⟨(criterion _).2 design.1,fun h => design.2 ((criterion _).1 h)⟩

end Aquinas.TheSpeakerTheThanksgivingAndThePresentIndicative
