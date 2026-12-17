import Scholasticism.Aquinas.SignsOfCharacterAndTheIntentionOfAProfessionDisputed

namespace Aquinas.TheObjectOfPretenseAndItsFurtherEndsDisputed

/-- II-II.111.3, arg. 1. The objection notices that fasting, prayer and alms can all appear in Matthew 6. Its proposed inference would make what is represented determine the kind of the representing act. -/
theorem diversity_of_the_virtues_represented_does_not_entail_diversity_in_the_kind_of_representation
    {A V K : Type}
    (represents : A → V)
    (kind : A → K)
    (fast gift : A)
    (differentVirtues : represents fast ≠ represents gift)
    (disputedCriterion : ∀ a b, kind a = kind b → represents a = represents b) :
    kind fast ≠ kind gift := fun h => differentVirtues (disputedCriterion fast gift h)

/-- II-II.111.3, arg. 2. The objection invokes the opposition of guile to simplicity and of cunning to prudence. To exclude a relation to truthfulness one needs a further exclusivity premise. -/
theorem a_relation_to_guile_excludes_opposition_to_truth_only_if_these_oppositions_are_exclusive
    {A : Type}
    (involvesGuile opposesSimplicity opposesTruth : A → Prop)
    (act : A)
    (relation : involvesGuile act)
    (guile : ∀ a, involvesGuile a → opposesSimplicity a)
    (exclusive : ∀ a, opposesSimplicity a → ¬ opposesTruth a) :
    ¬ opposesTruth act := exclusive act (guile act relation)

/-- II-II.111.3, arg. 3. The objection follows the Gloss on Job 27 regarding gain and praise. The reply distinguishes the remote purpose from the object that makes this act a pretense. -/
theorem classifying_hypocrisy_by_glory_or_gain_requires_taking_a_further_end_as_its_specifying_end
    {A G : Type}
    (remote specifying : A → G)
    (pretense : A)
    (gain : G)
    (purpose : remote pretense = gain)
    (identification : ∀ a, specifying a = remote a) :
    specifying pretense = gain := (identification pretense).trans purpose

/-- II-II.111.3, s. c.. The contrary reasons from simulation as a lie in action. The proof applies the article’s criterion to its represented object. It concerns the direct opposition under that aspect. -/
theorem the_direct_opposition_of_hypocrisy_to_truth_follows_by_its_false_representation_of_character
    {A : Type}
    (feignsVirtue misrepresentsSelf directlyOpposesTruth : A → Prop)
    (hypocrisy : A)
    (pretense : feignsVirtue hypocrisy)
    (formalSign : ∀ a, feignsVirtue a → misrepresentsSelf a)
    (opposed : ∀ a, misrepresentsSelf a → directlyOpposesTruth a) :
    directlyOpposesTruth hypocrisy := Aquinas.PretenseAndHypocrisy.direct_opposition_of_hypocrisy_follows_its_representational_object feignsVirtue misrepresentsSelf directlyOpposesTruth hypocrisy pretense formalSign opposed

/-- II-II.111.3, ad 1. The reply treats the works of the virtue as signs in the hypocrite’s act. In its proposed example the intended appearance can be present as an end while the acquisition of virtue is absent as an end. -/
theorem seeking_the_appearance_of_a_virtue_and_seeking_to_possess_it_are_distinct_ends
    {A V : Type}
    (seeksAppearance seeksPossession : A → V → Prop)
    (act : A)
    (virtue : V)
    (shown : seeksAppearance act virtue)
    (notSought : ¬ seeksPossession act virtue) :
    ¬ (∀ a v, seeksAppearance a v → seeksPossession a v) := fun h => notSought (h act virtue shown)

/-- II-II.111.3, ad 2. Aquinas expressly returns to the earlier distinction. Truthfulness considers conformity of sign and signified. Simplicity considers the unity of the end intended and professed. Their application to the same act is compatible. -/
theorem agreement_of_the_inward_and_professed_end_excludes_the_duplicity_to_which_simplicity_is_opposed
    {A G : Type}
    (professed intended : A → G)
    (duplicitous : A → Prop)
    (act : A)
    (agreement : professed act = intended act)
    (splitsEnds : ∀ a, duplicitous a → professed a ≠ intended a) :
    ¬ duplicitous act := Aquinas.TruthAsAMeasureAndTruthfulnessAsAVirtueDisputed.simplicity_excludes_a_mismatch_between_the_intended_and_professed_end professed intended duplicitous act agreement splitsEnds

/-- II-II.111.3, ad 3. Aquinas cites the case of delight in the pretense itself. The proximate purpose remains while either common further purpose can be absent. -/
theorem the_proximate_end_identifying_pretense_can_be_present_even_without_a_further_purpose_of_gain_or_glory
    {A : Type}
    (showsFalsePersona seeksGain seeksGlory : A → Prop)
    (act : A)
    (near : showsFalsePersona act)
    (gainAbsent : ¬ seeksGain act)
    (gloryAbsent : ¬ seeksGlory act) :
    ¬ (∀ a, showsFalsePersona a → seeksGain a ∨ seeksGlory a) := fun h => (h act near).elim gainAbsent gloryAbsent

/-- II-II.111.4, arg. 1. The first objection cites glosses on Isaiah, Job and Lamentations. A universal conclusion about gravity needs the severe comparison with acknowledged mortal faults to extend to every instance. -/
theorem the_argument_from_the_glosses_requires_their_comparison_to_apply_to_every_case_of_pretense
    {A : Type}
    (hypocritical atLeastAsGraveAsMortal mortal : A → Prop)
    (scope : ∀ a, hypocritical a → atLeastAsGraveAsMortal a)
    (threshold : ∀ a, atLeastAsGraveAsMortal a → mortal a) :
    ∀ a, hypocritical a → mortal a := fun a h => threshold a (scope a h)

/-- II-II.111.4, arg. 2. The objection connects Gregory’s description of hypocrisy proceeding from malice with sin against the Holy Spirit. It needs a uniform account of the kind of malice throughout. -/
theorem the_appeal_to_gregory_depends_on_taking_malice_in_the_maximally_grave_sense_in_every_case
    {A : Type}
    (hypocritical fromMalice againstSpirit grave : A → Prop)
    (gregory : ∀ a, hypocritical a → fromMalice a)
    (identification : ∀ a, fromMalice a → againstSpirit a)
    (gravity : ∀ a, againstSpirit a → grave a) :
    ∀ a, hypocritical a → grave a := fun a h => gravity a (identification a (gregory a h))

/-- II-II.111.4, arg. 3. The objection uses Job 13 and 36. Aquinas later specifies the scriptural sense of one concerned solely with appearing holy. The objection’s universal force depends on the range of that description. -/
theorem the_reading_of_jobs_exclusion_from_divine_vision_requires_the_scriptural_sense_of_hypocrite
    {A : Type}
    (calledHypocrite excludedFromVision mortal : A → Prop)
    (job : ∀ a, calledHypocrite a → excludedFromVision a)
    (measure : ∀ a, excludedFromVision a → mortal a) :
    ∀ a, calledHypocrite a → mortal a := fun a h => measure a (job a h)

/-- II-II.111.4, s. c. 1. The first contrary moves by analogy from a nonmortal lie in speech to pretense. The proof makes explicit the needed correspondence in gravity and in kind of sign. -/
theorem the_comparison_with_lying_in_words_needs_a_corresponding_witness_for_lying_in_deeds
    {A : Type}
    (verbalLie feigning grave : A → Prop)
    (corresponding : A → A)
    (lie : A)
    (spoken : verbalLie lie)
    (light : ¬ grave lie)
    (enacted : ∀ a, verbalLie a → feigning (corresponding a))
    (measure : ∀ a, grave (corresponding a) → grave a) :
    ∃ a, feigning a ∧ ¬ grave a := ⟨corresponding lie,enacted lie spoken,fun h => light (measure lie h)⟩

/-- II-II.111.4, s. c. 2. The contrary assesses the desire to appear good on its own. An end that does not oppose charity cannot yield grave fault under the precise description of gravity through the end. -/
theorem the_desire_to_appear_good_considered_alone_does_not_supply_an_end_contrary_to_charity
    {A : Type}
    (endAgainstCharity graveByEnd : A → Prop)
    (appearance : A)
    (compatible : ¬ endAgainstCharity appearance)
    (grounding : ∀ a, graveByEnd a → endAgainstCharity a) :
    ¬ graveByEnd appearance := fun h => compatible (grounding appearance h)

/-- II-II.111.4, s. c. 3. The third contrary cites Gregory on vainglory as a source of hypocrisy. A nonmortal instance cannot alone establish gravity through this particular cause. -/
theorem deriving_gravity_from_vainglory_alone_would_require_a_grave_instance_of_vainglory
    {A : Type}
    (motiveOf : A → A)
    (grave graveByMotive : A → Prop)
    (caseAct : A)
    (venialMotive : ¬ grave (motiveOf caseAct))
    (measure : ∀ a, graveByMotive a → grave (motiveOf a)) :
    ¬ graveByMotive caseAct := fun h => venialMotive (measure caseAct h)

end Aquinas.TheObjectOfPretenseAndItsFurtherEndsDisputed
