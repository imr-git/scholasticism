import Scholasticism.Aquinas.OrderOfAssumption
import Scholasticism.Lombard.DeathAndPersonalUnionArguments
import Scholasticism.Aquinas.PriorLoveOpenedAccessAndTheGloryOfTheBody

namespace Aquinas.TheDeathOfTheHumanSubjectAndThePermanenceOfTheUnion

/-- III.50.1, arg. 1. The objector compares the principle of heat with cold, then reads the Psalm about the fountain of life. The exclusion of death holds for the respect under which the source gives life. Its extension to every nature of the person is a further step. -/
theorem the_objection_from_the_fountain_of_life_requires_predication_in_one_respect
    {R : Type}
    (divinity : R)
    (sourceOfLife dies : R → Prop)
    (psalm : sourceOfLife divinity)
    (contraries : ∀ r, sourceOfLife r → ¬ dies r) :
    ¬ dies divinity := contraries _ psalm

/-- III.50.1, ad 1. The reply quotes the Contra Felicianum under Augustine’s name, as does Lombard III.21. The passage is in the work attributed to Vigilius of Thapsus, c.14 in PL 42. The shared argument rules out the claim that a person’s undergoing death entails loss of life-giving power under every description. -/
theorem the_words_about_the_fountain_of_life_exclude_losing_divine_power_when_death_is_predicated_of_its_subject
    {S : Type}
    (word : S)
    (undergoesDeath givesLife : S → Prop)
    (passion : undergoesDeath word)
    (source : givesLife word) :
    (undergoesDeath word ∧ givesLife word) ∧ ¬ (∀ p, undergoesDeath p → ¬ givesLife p) := ⟨⟨passion,source⟩,Lombard.the_loss_of_human_life_does_not_end_the_sources_power_to_give_life word undergoesDeath givesLife passion source⟩

/-- III.50.1, arg. 2. The objection ranks death as a greater defect than illness because illness can lead to death. From the attributed rejection of illness, excluding death requires a rule carrying unfitness upward with severity. -/
theorem a_greater_defect_would_be_unfitting_if_fittingness_depended_on_severity_alone
    {F : Type}
    (illness death : F)
    (moreSevere : F → F → Prop)
    (fitting : F → Prop)
    (order : moreSevere death illness)
    (earlier : ¬ fitting illness)
    (scale : ∀ a b, moreSevere a b → fitting a → fitting b) :
    ¬ fitting death := fun h => earlier (scale _ _ order h)

/-- III.50.1, ad 2. Aquinas distinguishes a voluntary acceptance of death in these circumstances from a death necessitated by illness. Given the account’s exclusion of illness as the cause, its affirmation of real death supplies no universal inference from death to prior sickness. -/
theorem voluntary_acceptance_and_absence_of_death_by_illness_answer_different_questions
    {P : Type}
    (christ : P)
    (died byIllness willinglyAccepted : P → Prop)
    (narrative : died christ ∧ willinglyAccepted christ)
    (manner : ¬ byIllness christ) :
    (died christ ∧ willinglyAccepted christ) ∧ ¬ (∀ p, died p → byIllness p) := ⟨narrative,fun all => manner (all _ narrative.1)⟩

/-- III.50.1, arg. 3. John 10 presents life as the end of Christ’s coming. The maxim that contrary does not cause contrary excludes the direct causal relation for the opposed terms under that reading. -/
theorem a_prohibition_on_direct_causation_between_opposites_reaches_only_the_direct_relation
    {E : Type}
    (death life : E)
    (contrary directlyProduces : E → E → Prop)
    (opposition : contrary death life)
    (maxim : ∀ a b, contrary a b → ¬ directlyProduces a b) :
    ¬ directlyProduces death life := maxim _ _ opposition

/-- III.50.1, ad 3. Aquinas distinguishes per se and incidental causality. The bearer’s death can remove another’s penal obstacle to life. By composing removal and obstruction one obtains a mediate route even where immediate production of the contrary is excluded. -/
theorem removing_an_obstacle_to_life_explains_an_indirect_relation_of_death_to_life
    {E : Type}
    (death penalty life : E)
    (removes obstructs direct : E → E → Prop)
    (satisfaction : removes death penalty)
    (barrier : obstructs penalty life)
    (opposites : ¬ direct death life) :
    (∃ middle, removes death middle ∧ obstructs middle life) ∧ ¬ direct death life := ⟨⟨penalty,satisfaction,barrier⟩,opposites⟩

/-- III.50.1, s. c.. John 11 gives both the high priest’s statement and the narrator’s judgment that he spoke prophetically concerning the people. Distinguishing the saying from the interpretation identifies the beneficiary within the evangelist’s reading. -/
theorem the_evangelists_interpretation_can_assign_a_prophetic_sense_to_caiaphass_speech
    {U P : Type}
    (utterance : U)
    (people : P)
    (spokenOf propheticFor : U → P → Prop)
    (construedAsProphecy : U → Prop)
    (words : spokenOf utterance people)
    (narrator : construedAsProphecy utterance)
    (interpretation : ∀ u p, spokenOf u p → construedAsProphecy u → propheticFor u p) :
    ∃ u, propheticFor u people ∧ spokenOf u people := ⟨utterance,interpretation _ _ words narrator,words⟩

/-- III.50.1, co.. Aquinas’s second of five reasons invokes Eusebius. A sudden disappearance might be explained without admitting mortal flesh. The combination of observed death and resurrection supplies the missing testimony on the stated rule of evidence. This proves a difference in the available warrant and leaves the other four considerations distinct. -/
theorem the_possibility_of_a_phantom_reading_marks_the_evidential_difference_between_disappearance_and_attested_death
    {E : Type}
    (departure passion : E)
    (suggestsPhantom witnessToMortality : E → Prop)
    (died rose : E → Prop)
    (phantom : suggestsPhantom departure ∧ ¬ witnessToMortality departure)
    (history : died passion ∧ rose passion)
    (witness : ∀ e, died e → rose e → witnessToMortality e) :
    (suggestsPhantom departure ∧ witnessToMortality passion) ∧ departure ≠ passion := by
  have evidence := witness _ history.1 history.2
  exact ⟨⟨phantom.1,evidence⟩,fun same => phantom.2 (same.symm ▸ evidence)⟩

/-- III.50.2, arg. 1. The evidence is the cry of Matthew 27 and a saying of Ambrose. The quoted sentence is in Ambrose’s exposition of Luke X.127. The objector takes his separation to indicate a dissolution of personal union. The earlier interpretation in Lombard supplies a rival account. -/
theorem a_literal_personal_separation_would_follow_if_the_cry_of_abandonment_meant_the_dissolution_of_union
    {T : Type}
    (cry : T)
    (forsaken united : T → Prop)
    (matthew : forsaken cry)
    (interpretation : ∀ t, forsaken t → ¬ united t) :
    ¬ united cry := interpretation _ matthew

/-- III.50.2, ad 1. Lombard III.21 c.1 distinguished the failure to exercise death-preventing protection from the dissolution of union. Aquinas shares that reading and adds the alternative of the unfulfilled conditional petition about the cup. The formal argument here reconstructs the first reading. -/
theorem abandonment_as_withholding_protection_is_compatible_with_continuing_personal_union
    (died protectedFromDeath united : Prop)
    (event : died)
    (protection : protectedFromDeath → ¬ died)
    (continuity : united) :
    ¬ protectedFromDeath ∧ united ∧ ¬ (¬ protectedFromDeath → ¬ united) := Lombard.the_actual_death_excludes_the_exercise_of_the_protection_that_would_have_prevented_it died protectedFromDeath united event protection continuity

/-- III.50.2, arg. 2. The objection moves from the soul’s mediating the assumption to its continued presence as a necessary condition. That latter condition and its absence would indeed entail separation. -/
theorem loss_of_a_middle_term_ends_union_only_if_the_middle_term_remains_necessary_to_it
    {T : Type}
    (death : T)
    (soulPresent united : T → Prop)
    (separation : ¬ soulPresent death)
    (bridge : ∀ t, united t → soulPresent t) :
    ¬ united death := fun h => separation (bridge _ h)

/-- III.50.2, ad 2. Aquinas distinguishes a soul by which flesh belongs to human nature from a bond which must remain in place. He appeals to a remaining order to resurrection. III.6.1 ad 3 supplies a countermodel to the move from initial mediation to continued necessary presence. The present conclusion applies that logical point to the stated order of the dead flesh. -/
theorem the_source_of_fleshly_aptitude_at_assumption_need_not_be_a_link_required_to_preserve_the_union
    (orderedToRising personallyUnited : Prop)
    (order : orderedToRising)
    (continuity : orderedToRising → personallyUnited) :
    personallyUnited ∧ (∃ present persists : Bool → Prop, persists true ∧ ¬ present true ∧ ¬ (∀ t, persists t → present t)) := by
  obtain ⟨present,_,persists,_,_,_,holds,absent,limit⟩ := Aquinas.OrderOfAssumption.mediation_at_inception_does_not_imply_continued_presence
  exact ⟨continuity order,present,persists,holds,absent,limit⟩

/-- III.50.2, arg. 3. The soul’s presence formally animates the body. The objector ranks divine power above the soul’s. The argument requires that a greater power make the same effect necessary by its presence. -/
theorem power_rank_would_entail_living_flesh_only_if_greater_power_ensured_the_same_mode_of_vivification
    {A : Type}
    (divinity soul : A)
    (stronger : A → A → Prop)
    (necessitatesLife : A → Prop)
    (rank : stronger divinity soul)
    (animation : necessitatesLife soul)
    (transfer : ∀ a b, stronger a b → necessitatesLife b → necessitatesLife a) :
    necessitatesLife divinity := transfer _ _ rank animation

/-- III.50.2, ad 3. Aquinas identifies the soul as form and the power of God as efficient. If animation by a present form entails life, a dead body lacks such animation. The continuing efficient union then refutes the proposed inference from that union to formal animation. -/
theorem formal_animation_and_efficient_power_have_different_conditions_for_the_life_of_a_body
    {B : Type}
    (body : B)
    (animated alive efficientUnion : B → Prop)
    (death : ¬ alive body)
    (form : ∀ b, animated b → alive b)
    (union : efficientUnion body) :
    (efficientUnion body ∧ ¬ animated body) ∧ ¬ (∀ b, efficientUnion b → animated b) := by
  have absent : ¬ animated body := fun h => death (form _ h)
  exact ⟨⟨union,absent⟩,fun all => absent (all _ union)⟩

/-- III.50.2, s. c.. The creed says of the Son that he was buried. Given the rule that what belongs to the human body is truly said of him by reason of union, this specific predicate after death supplies an instance of the continuing union. -/
theorem the_creeds_burial_predicate_requires_a_personal_subject_for_the_body_in_the_tomb
    {T : Type}
    (burial : T)
    (predicatedOfSon bodilyEvent united : T → Prop)
    (creed : predicatedOfSon burial)
    (nature : bodilyEvent burial)
    (predication : ∀ t, predicatedOfSon t → bodilyEvent t → united t) :
    ∃ t, bodilyEvent t ∧ united t := ⟨burial,nature,predication _ creed nature⟩

/-- III.50.3, arg. 1. John 10 assigns authority over laying down life to the speaker. If every such exercise required separation of the speaker from the soul, attributing the exercise to the Word would yield the proposed separation. The reply distinguishes the flesh which parts with the soul from the source of its power. -/
theorem the_objection_identifies_the_speaker_of_john_ten_with_what_is_sundered_from_the_soul
    {P : Type}
    (word : P)
    (exercises partedFromSoul : P → Prop)
    (john : exercises word)
    (interpretation : ∀ p, exercises p → partedFromSoul p) :
    partedFromSoul word := interpretation _ john

/-- III.50.3, ad 1. Augustine Tractate on John 47.10–12 distinguishes the flesh from the source of its power. The soul is not severed from itself or from the Word. Thus the predicate of separation and the predicate of supplying power can be distributed to distinct terms of the account. -/
theorem the_flesh_can_be_the_party_that_parts_with_the_soul_while_the_word_is_the_source_of_its_power
    {P : Type}
    (flesh word soul : P)
    (laysDown : P → P → Prop)
    (empowers : P → P → Prop)
    (separation : laysDown flesh soul)
    (abode : ¬ laysDown word soul)
    (authority : empowers word flesh) :
    (laysDown flesh soul ∧ empowers word flesh) ∧ flesh ≠ word := ⟨⟨separation,authority⟩,fun same => abode (same ▸ separation)⟩

/-- III.50.3, arg. 2. The objection reads the profession transmitted under Athanasius’s name as requiring a new personal assumption of all the parts. Under its strong reading the soul itself would have to have been relinquished. -/
theorem a_new_assumption_of_every_constituent_would_include_a_prior_loss_of_the_soul
    {P : Type}
    (soul flesh : P)
    (partOfWhole lost : P → Prop)
    (assumption : Prop)
    (parts : partOfWhole soul ∧ partOfWhole flesh)
    (reading : assumption → (∀ p, partOfWhole p → lost p))
    (renewed : assumption) :
    lost soul ∧ lost flesh := ⟨reading renewed _ parts.1,reading renewed _ parts.2⟩

/-- III.50.3, ad 2. The reply shares Lombard III.21’s distinction between a new personal assumption and restoration of the whole. A prior loss of all constituents would require the admitted soul to have been lost. The restored composition thus need not be read as a second personal union. -/
theorem renewed_wholeness_by_reunion_of_parts_can_coexist_with_continuing_assumption_of_the_parts
    {P : Type}
    (soul flesh : P)
    (partOfWhole lost : P → Prop)
    (newUnion reunited : Prop)
    (both : partOfWhole soul ∧ partOfWhole flesh)
    (strongReading : newUnion → (∀ p, partOfWhole p → lost p))
    (abiding : ¬ lost soul)
    (resurrection : reunited) :
    reunited ∧ ¬ newUnion := ⟨resurrection,Lombard.reassuming_the_whole_man_as_a_new_personal_union_would_require_losing_the_soul soul flesh partOfWhole lost newUnion both strongReading abiding⟩

/-- III.50.3, arg. 3. The objection assumes that union with the soul permits the abstract identification of Word and soul. Since the soul is the form of the body, the assumed identity would transmit this predicate to the Word, in conflict with the stated divine condition. -/
theorem identifying_the_word_with_every_united_part_would_identify_him_with_the_form_of_the_body
    {P : Type}
    (word soul : P)
    (formOfBody : P → Prop)
    (soulRole : formOfBody soul)
    (divine : ¬ formOfBody word) :
    word ≠ soul := fun same => divine (same.symm ▸ soulRole)

/-- III.50.3, ad 3. The reply makes the Word a possessor of human nature and of its parts. Together with their distinct roles the relation of having a soul supplies a counterexample to the unrestricted identification of possessor and possessed. -/
theorem having_a_soul_and_being_the_soul_are_distinct_forms_of_predication
    {P : Type}
    (word soul : P)
    (has : P → P → Prop)
    (formalPrinciple : P → Prop)
    (assumption : has word soul)
    (soulRole : formalPrinciple soul)
    (divine : ¬ formalPrinciple word) :
    has word soul ∧ ¬ (∀ a b, has a b → a = b) := ⟨assumption,fun all => divine ((all _ _ assumption).symm ▸ soulRole)⟩

/-- III.50.3, arg. 4. The objection takes separation of body and soul to require different hypostases. Attributing each to the same Word would then be inconsistent. This conditional isolates the disputed inference from separation to independent subsistence. -/
theorem numerically_distinct_personal_subjects_would_follow_if_separated_parts_had_to_subsist_independently
    {P H : Type}
    (body soul : P)
    (hypostasis : P → H)
    (separate : P → P → Prop)
    (death : separate body soul)
    (independence : ∀ a b, separate a b → hypostasis a ≠ hypostasis b) :
    hypostasis body ≠ hypostasis soul := independence _ _ death

/-- III.50.3, ad 4. John Damascene III.27 gives the personal premise. The distinct locations of the separated parts need not distribute them over different hypostases. Lombard III.22 formulates the same distinction with the tomb and the descent. Given a common subject their separation in place also defeats the inference from different places to distinct persons. -/
theorem different_locations_of_the_parts_leave_one_hypostasis_as_the_subject_of_burial_and_descent
    {P H L : Type}
    (word : H)
    (body soul : P)
    (tomb below : L)
    (whereAt : P → L)
    (subject : P → H)
    (burial : whereAt body = tomb)
    (descent : whereAt soul = below)
    (places : tomb ≠ below)
    (flesh : subject body = word)
    (spirit : subject soul = word) :
    (whereAt body ≠ whereAt soul ∧ subject body = subject soul) ∧ ¬ (∀ a b, whereAt a ≠ whereAt b → subject a ≠ subject b) := by
  have pair := Lombard.different_locations_of_soul_and_body_do_not_require_two_personal_subjects word body soul tomb below whereAt subject burial descent places flesh spirit
  exact ⟨pair,fun all => all _ _ pair.1 pair.2⟩

/-- III.50.3, s. c.. John Damascene III.27 affirms separation of soul and flesh and continuing union of the Word to both. The two claims together give a counterexample to the principle that things united to a common term must themselves remain united to one another. -/
theorem damascenes_distinct_unions_block_transitivity_of_the_separation
    {P : Type}
    (word flesh soul : P)
    (united : P → P → Prop)
    (damascene : united word flesh ∧ united word soul)
    (death : ¬ united flesh soul) :
    ¬ (∀ a b c, united a b → united a c → united b c) := fun all => death (all _ _ _ damascene.1 damascene.2)

end Aquinas.TheDeathOfTheHumanSubjectAndThePermanenceOfTheUnion
