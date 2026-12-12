import Scholasticism.Aquinas.AVisibleEndAndTheModeOfGloriousBrightness

namespace Aquinas.WitnessesToGloryAndTheTwoVoices

/-- III.45.3, arg. 1. The objection prefers angels on the ground of earlier experiential knowledge. Its condition excludes human witnesses only if seeing the present manifestation is insufficient without having experienced the future state. -/
theorem angelic_witnesses_are_required_only_if_prior_experience_of_the_full_promised_glory_is_necessary_for_every_witness
    {P : Type}
    (disciple : P)
    (priorExperience mayWitness : P → Prop)
    (earlier : ¬ priorExperience disciple)
    (condition : ∀ p, mayWitness p → priorExperience p) :
    ¬ mayWitness disciple := fun h => earlier (condition _ h)

/-- III.45.3, ad 1. Aquinas answers that the manifestation is of bodily glory proper to human beings. Given its purpose of encouraging the intended recipients, a human witness need not have possessed bodily glory beforehand. -/
theorem the_appropriateness_of_human_witnesses_can_follow_from_the_bodily_good_promised_to_them
    {P : Type}
    (disciple : P)
    (addressed seesPreview apt priorExperience : P → Prop)
    (matthew : addressed disciple ∧ seesPreview disciple)
    (endOfSign : ∀ p, addressed p → seesPreview p → apt p)
    (wayfarer : ¬ priorExperience disciple) :
    (apt disciple ∧ ¬ priorExperience disciple) ∧ ¬ (∀ p, apt p → priorExperience p) := by
  have witness := endOfSign disciple matthew.1 matthew.2
  exact ⟨⟨witness,wayfarer⟩,fun necessary => wayfarer (necessary _ witness)⟩

/-- III.45.3, arg. 2. The objection reports a gloss suggesting that angels produced appearances or represented these persons. Under that hypothesis an appearance resembling the prophets would not itself supply their personal testimony. -/
theorem the_glosss_proposed_angelic_representation_would_exclude_personal_witness_by_moses_and_elijah_if_they_were_absent
    {P : Type}
    (moses elijah : P)
    (personallyPresent personalWitness : P → Prop)
    (gloss : ¬ personallyPresent moses ∧ ¬ personallyPresent elijah)
    (witnessRule : ∀ p, personalWitness p → personallyPresent p) :
    ¬ personalWitness moses ∧ ¬ personalWitness elijah := ⟨fun h => gloss.1 (witnessRule _ h),fun h => gloss.2 (witnessRule _ h)⟩

/-- III.45.3, ad 2. Aquinas explicitly rejects the ascription of the Book of the Wonders of Scripture to Augustine and follows a reading of Jerome. Moses’ soul manifests through an assumed body and Elijah appears in his own. The reality of their witness does not entail identical modes of presence. -/
theorem two_personally_present_witnesses_can_appear_through_different_bodily_modes
    {P : Type}
    (moses elijah : P)
    (personallyPresent inOwnBody : P → Prop)
    (mosesCase : personallyPresent moses ∧ ¬ inOwnBody moses)
    (elijahCase : personallyPresent elijah ∧ inOwnBody elijah) :
    (personallyPresent moses ∧ personallyPresent elijah) ∧ ¬ (∀ p, personallyPresent p → inOwnBody p) := ⟨⟨mosesCase.1,elijahCase.1⟩,fun same => mosesCase.2 (same moses mosesCase.1)⟩

/-- III.45.3, arg. 3. Acts 10 concerns the witness of the prophets to Christ. The objection treats testimony in their writings as a demand for personal presence on this occasion. The inference needs the universal rule connecting these forms. -/
theorem the_testimony_of_all_prophets_requires_their_presence_on_the_mountain_only_if_all_must_testify_there_in_person
    {P : Type}
    (prophet : P)
    (testifies present : P → Prop)
    (acts : testifies prophet)
    (sameScene : ∀ p, testifies p → present p) :
    present prophet := sameScene _ acts

/-- III.45.3, ad 3. Chrysostom supplies multiple grounds for the presence of two figures and Hilary reads them as representatives of the Law and Prophets. One pair can express two distinctions at once, without requiring the presence of every prophet. -/
theorem moses_and_elijah_together_can_represent_law_and_prophets_and_also_contrast_the_dead_with_the_living
    {P : Type}
    (moses elijah : P)
    (present law prophets dead living : P → Prop)
    (mosesCase : present moses ∧ law moses ∧ dead moses)
    (elijahCase : present elijah ∧ prophets elijah ∧ living elijah) :
    (∃ p, present p ∧ law p ∧ dead p) ∧ (∃ p, present p ∧ prophets p ∧ living p) := ⟨⟨moses,mosesCase⟩,⟨elijah,elijahCase⟩⟩

/-- III.45.3, arg. 4. The objection starts from the glory promised to all believers. The appearance of partiality depends on treating every promised beneficiary as an obligatory direct witness. -/
theorem the_universal_scope_of_the_promise_requires_every_disciples_immediate_presence_only_given_an_extra_condition_on_instruction
    {P : Type}
    (other : P)
    (promised mustAttend : P → Prop)
    (hope : promised other)
    (condition : ∀ p, promised p → mustAttend p) :
    mustAttend other := condition _ hope

/-- III.45.3, ad 4. Aquinas compares the three disciples’ first hearing with later proclamation following the Resurrection. The earlier account of authorized intermediaries in III.42.3 supplies the route from the chosen witnesses to the rest. The order of publication is a further condition. -/
theorem selected_witnesses_can_carry_the_mountains_testimony_to_later_hearers_without_immediate_publication
    {E : Type}
    (three others teaching : E)
    (instructed transmits : E → E → Prop)
    (immediatePublication : E → Prop)
    (chosen : instructed teaching three)
    (mission : transmits three others)
    (delay : ¬ immediatePublication teaching) :
    (∃ p, instructed teaching p ∧ transmits p others) ∧ ¬ immediatePublication teaching := ⟨Aquinas.Tertia.limited_initial_instruction_can_serve_an_intention_of_public_disclosure E three others instructed transmits teaching chosen mission,delay⟩

/-- III.45.4, arg. 1. The objection joins Job 33:14 about speaking once to the already attested voice at baptism. Its restriction on announcing sonship again depends on imposing uniqueness of eternal speaking on every audible testimony. -/
theorem a_single_eternal_utterance_forbids_two_temporal_voices_only_if_every_sensible_voice_is_the_eternal_generation
    {E : Type}
    (jordan mountain : E)
    (testifies : E → Prop)
    (first : testifies jordan)
    (occasions : jordan ≠ mountain)
    (uniqueness : ∀ s t, testifies s → testifies t → s = t) :
    ¬ testifies mountain := fun h => occasions (uniqueness _ _ first h)

/-- III.45.4, ad 1. Aquinas relates Job’s unity to the eternal Word and then distinguishes the two purposes of the spoken testimonies. Identity of content leaves the signs of grace in baptism and bodily glory on the mountain distinct. -/
theorem two_occasions_can_share_the_content_of_the_fathers_testimony_and_differ_in_the_good_the_testimony_signifies
    {E C A : Type}
    (jordan mountain : E)
    (content : E → C)
    (aim : E → A)
    (oneSon : content jordan = content mountain)
    (twoEnds : aim jordan ≠ aim mountain) :
    (content jordan = content mountain ∧ aim jordan ≠ aim mountain) ∧ jordan ≠ mountain := ⟨⟨oneSon,twoEnds⟩,fun e => twoEnds (congrArg aim e)⟩

/-- III.45.4, arg. 2. The objection compares the Father’s declaration at baptism with the corresponding declaration on the mountain. Its inference requires the same appearance of the Spirit in every such declaration. -/
theorem absence_of_the_dove_excludes_a_second_trinitarian_manifestation_only_if_it_requires_the_same_sensible_form
    {E : Type}
    (mountain : E)
    (hasDove fittingVoice : E → Prop)
    (different : ¬ hasDove mountain)
    (requirement : ∀ e, fittingVoice e → hasDove e) :
    ¬ fittingVoice mountain := fun h => different (requirement _ h)

/-- III.45.4, ad 2. Aquinas associates the dove with innocence and the cloud with glory and repose. The earlier distinction between source and form, proved for dove and fire in III.39.6, applies to the baptism and the mountain as distinct occasions. Each is read as a Trinitarian manifestation. -/
theorem the_dove_and_the_bright_cloud_can_signify_the_same_spirit_by_forms_suited_to_different_gifts
    {E P S : Type}
    (jordan mountain : E)
    (source : E → P)
    (form : E → S)
    (dove cloud : S)
    (manifestsTrinity : E → Prop)
    (oneSpirit : source jordan = source mountain)
    (first : form jordan = dove)
    (second : form mountain = cloud)
    (shapes : dove ≠ cloud)
    (manifestations : manifestsTrinity jordan ∧ manifestsTrinity mountain) :
    (source jordan = source mountain ∧ form jordan ≠ form mountain) ∧ (manifestsTrinity jordan ∧ manifestsTrinity mountain) := ⟨(Aquinas.TheOpenedHeavensAndTheDescentOfTheVisibleSign.dove_and_fire_can_signify_different_effects_of_one_spirit_on_different_occasions jordan mountain source form dove cloud oneSpirit first second shapes).1,manifestations⟩

/-- III.45.4, arg. 3. The objector notes that Christ’s teaching followed baptism and yet no express command to listen was then added. The conclusion requires uniformity in the wording and function of the second testimony. -/
theorem the_absence_of_a_command_to_listen_at_baptism_excludes_it_on_the_mountain_only_if_the_two_testimonies_have_identical_additions
    {E : Type}
    (jordan mountain : E)
    (bidsListen : E → Prop)
    (baptism : ¬ bidsListen jordan)
    (uniformity : bidsListen mountain → bidsListen jordan) :
    ¬ bidsListen mountain := fun h => baptism (uniformity h)

/-- III.45.4, ad 3. The reply distinguishes grace actually conferred from glory still promised in speech. Within that distinction Christ’s hearers must listen to the promise about the future glory. The baptismal form need not contain the same command. -/
theorem a_promised_good_can_make_listening_appropriate_whereas_an_earlier_gift_is_already_communicated_in_act
    {E : Type}
    (baptism mountain : E)
    (confersGrace promisesGlory bidsListen : E → Prop)
    (grace : confersGrace baptism)
    (future : promisesGlory mountain)
    (purpose : ∀ e, promisesGlory e → bidsListen e) :
    confersGrace baptism ∧ bidsListen mountain := ⟨grace,purpose mountain future⟩

/-- III.45.4, arg. 4. The objection reads the fall of the disciples in Matthew 17 beside John 16 on what they cannot presently bear. Equating fear with complete inability would forbid the disclosure. -/
theorem the_disciples_fear_would_rule_out_the_testimony_if_every_fear_showed_a_total_incapacity_for_what_was_said
    {E : Type}
    (particular : E)
    (frightens canBear apt : E → Prop)
    (matthew : frightens particular)
    (inference : ∀ e, frightens e → ¬ canBear e)
    (measure : ∀ e, apt e → canBear e) :
    ¬ apt particular := fun h => inference _ matthew (measure _ h)

/-- III.45.4, ad 4. The Evangelist follows the fear with Christ’s summons to rise. Aquinas reads this sequence as signifying both human frailty before a glory beyond its powers and Christ’s help in leading the disciples toward it. Momentary fear does not give permanent incapacity. -/
theorem fear_at_the_excess_of_glory_and_subsequent_reassurance_can_belong_to_the_same_disciples
    {P T : Type}
    (witness : P)
    (hearing renewed : T)
    (afraid strengthened : P → T → Prop)
    (reaction : afraid witness hearing ∧ ¬ strengthened witness hearing)
    (restoration : strengthened witness renewed) :
    (afraid witness hearing ∧ strengthened witness renewed) ∧ hearing ≠ renewed := ⟨⟨reaction.1,restoration⟩,fun eq => reaction.2 (eq ▸ restoration)⟩

end Aquinas.WitnessesToGloryAndTheTwoVoices
