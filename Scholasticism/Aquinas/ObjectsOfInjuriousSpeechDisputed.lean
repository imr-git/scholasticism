import Scholasticism.Aquinas.KindsOfDepartureDisputed
import Scholasticism.Aquinas.FaithBlasphemy

namespace Aquinas.ObjectsOfInjuriousSpeechDisputed

/-- II-II.13.1, arg. 1. The objection identifies an intention to dishonor the Creator and appeals to this as a reason to classify the act under malevolence. -/
theorem an_injurious_intention_gives_a_volitional_description_of_the_speech_act
    {A : Type}
    (aimsAtDishonor displaysMalevolence : A → Prop)
    (utterance : A)
    (objectOfWill : aimsAtDishonor utterance)
    (moralDescription : ∀ a, aimsAtDishonor a → displaysMalevolence a) :
    ∃ a, aimsAtDishonor a ∧ displaysMalevolence a := ⟨utterance, objectOfWill, moralDescription utterance objectOfWill⟩

/-- II-II.13.1, arg. 2. The objection cites the gloss on Ephesians 4 and compares the immediate addressee with the formal object of faith. -/
theorem mentioning_a_saint_rather_than_god_challenges_a_classification_by_the_immediate_addressee
    {U : Type}
    (addressedToSaint addressedDirectlyToGod fitsImmediateObjectRule : U → Prop)
    (utterance : U)
    (saint : addressedToSaint utterance)
    (immediate : ¬ addressedDirectlyToGod utterance)
    (ruleOfReading : ∀ u, fitsImmediateObjectRule u → addressedDirectlyToGod u) :
    ∃ u, addressedToSaint u ∧ ¬ fitsImmediateObjectRule u := ⟨utterance, saint, fun h => immediate (ruleOfReading utterance h)⟩

/-- II-II.13.1, arg. 3. The objection treats the attribution of a divine property to a creature as one of the forms of the disputed speech. -/
theorem the_proposed_threefold_list_includes_a_statement_with_a_creature_as_its_subject
    {U : Type}
    (aboutCreature attributesWhatIsDivine listedForm : U → Prop)
    (claim : U)
    (subjectMatter : aboutCreature claim)
    (attribution : attributesWhatIsDivine claim)
    (enumeration : ∀ u, attributesWhatIsDivine u → listedForm u) :
    ∃ u, aboutCreature u ∧ listedForm u := ⟨claim, subjectMatter, enumeration claim attribution⟩

/-- II-II.13.1, s. c.. The authority puts First Timothy 1 on earlier blasphemy beside Paul’s explanation that he acted in ignorance and unbelief. -/
theorem paul_connects_the_speech_he_regrets_with_his_earlier_unbelief
    {A : Type}
    (describedAsBlasphemy inUnbelief : A → Prop)
    (pastAct : A)
    (firstDescription : describedAsBlasphemy pastAct)
    (setting : inUnbelief pastAct) :
    ∃ a, describedAsBlasphemy a ∧ inUnbelief a := ⟨pastAct, firstDescription, setting⟩

/-- II-II.13.1, ad 1. Aquinas gives the complete case both an intellectual and a volitional aspect, so attributing a motive does not displace the relation to confession. -/
theorem one_utterance_can_oppose_a_truth_and_express_a_hostile_intention
    {A : Type}
    (deniesDivineGoodness seeksDishonor : A → Prop)
    (utterance : A)
    (content : deniesDivineGoodness utterance)
    (motive : seeksDishonor utterance) :
    ¬ (∀ a, seeksDishonor a → ¬ deniesDivineGoodness a) := fun h => h utterance motive content

/-- II-II.13.1, ad 2. Aquinas argues by analogy with praise of God in the works of the saints. The relation of the work to God mediates the second reference. -/
theorem speech_about_a_saint_can_refer_indirectly_to_the_divine_work_in_that_person
    {U W : Type}
    (speaksAbout : U → W → Prop)
    (divineWork : W → Prop)
    (indirectlyConcernsGod : U → Prop)
    (speech : U)
    (work : W)
    (subjectMatter : speaksAbout speech work)
    (causalAttribution : divineWork work)
    (reference : ∀ u w, speaksAbout u w → divineWork w → indirectlyConcernsGod u) :
    indirectlyConcernsGod speech := reference speech work subjectMatter causalAttribution

/-- II-II.13.1, ad 3. Aquinas denies that the difference between a false affirmation and a false negation suffices to distinguish different kinds of cognitive fault. -/
theorem affirmation_and_negation_can_be_judged_by_a_single_body_of_knowledge
    {C H : Type}
    (judgedBy : C → H)
    (positive negative : C)
    (science : H)
    (distinctForms : positive ≠ negative)
    (affirmation : judgedBy positive = science)
    (negation : judgedBy negative = science) :
    ∃ x y, x ≠ y ∧ judgedBy x = judgedBy y := ⟨positive, negative, distinctForms, affirmation.trans negation.symm⟩

/-- II-II.13.2, arg. 1. The objection reads a gloss on Colossians 3 as saying that all subsequent items name lesser faults. -/
theorem treating_every_later_item_in_the_epistle_as_minor_would_classify_the_named_offense_as_minor
    {A : Type}
    (inLaterList minor : A → Prop)
    (speech : A)
    (placement : inLaterList speech)
    (universalReading : ∀ a, inLaterList a → minor a) :
    minor speech := universalReading speech placement

/-- II-II.13.2, arg. 2. The objection supposes that every mortal fault opposes a commandment and disputes that there is such a connection here. -/
theorem failure_to_identify_a_corresponding_commandment_would_exclude_mortal_fault_under_the_objections_rule
    {A C : Type}
    (opposes : A → C → Prop)
    (mortal : A → Prop)
    (speech : A)
    (decalogueCriterion : ∀ a, mortal a → ∃ c, opposes a c)
    (allegedAbsence : ¬ (∃ c, opposes speech c)) :
    ¬ mortal speech := fun h => allegedAbsence (decalogueCriterion speech h)

/-- II-II.13.2, arg. 3. The objection compares a sudden utterance with the movements preceding the deliberation needed for a fully voluntary fault. -/
theorem a_case_of_sudden_speech_without_deliberation_challenges_an_unqualified_imputation
    {A : Type}
    (hasWording deliberated fullyImputable : A → Prop)
    (outburst : A)
    (words : hasWording outburst)
    (unconsidered : ¬ deliberated outburst)
    (imputability : ∀ a, fullyImputable a → deliberated a) :
    ∃ a, hasWording a ∧ ¬ fullyImputable a := ⟨outburst, words, fun h => unconsidered (imputability outburst h)⟩

/-- II-II.13.2, s. c.. The counterargument uses the historical sanction in Leviticus 24 as evidence for the text’s classification, on Aquinas’s stated connection between that sanction and moral gravity. -/
theorem the_classification_in_leviticus_functions_as_a_textual_premise_for_a_comparison_of_gravity
    {A : Type}
    (bearsAncientSanction treatedAsGrave : A → Prop)
    (act : A)
    (leviticus : bearsAncientSanction act)
    (inference : ∀ a, bearsAncientSanction a → treatedAsGrave a) :
    treatedAsGrave act := inference act leviticus

/-- II-II.13.2, ad 1. Aquinas reads the gloss as introducing a mixed list and distinguishes some later items from all later items. -/
theorem the_presence_of_some_minor_items_in_a_list_need_not_make_every_item_minor
    {A : Type}
    (laterItem minor : A → Prop)
    (light grave : A)
    (lighter : laterItem light ∧ minor light)
    (weightier : laterItem grave ∧ ¬ minor grave) :
    (∃ a, laterItem a ∧ minor a) ∧ ¬ (∀ a, laterItem a → minor a) := ⟨⟨light, lighter⟩, fun h => weightier.2 (h grave weightier.1)⟩

/-- II-II.13.2, ad 2. Aquinas proposes the confession of one God and the command concerning the divine name as two routes for relating the offense to the Decalogue. -/
theorem a_case_can_come_under_a_commandment_by_its_relation_to_the_good_the_commandment_protects
    {A G : Type}
    (wrongs protects : A → G → Prop)
    (fallsUnder : A → A → Prop)
    (speech precept : A)
    (divineName : G)
    (useOfName : wrongs speech divineName)
    (protectedGood : protects precept divineName)
    (inclusion : ∀ a c g, wrongs a g → protects c g → fallsUnder a c) :
    fallsUnder speech precept := inclusion speech precept divineName useOfName protectedGood

/-- II-II.13.2, ad 3. The reply distinguishes unconsidered words from sudden speech whose signification the speaker understands, so the temporal feature does not settle voluntariness. -/
theorem suddenness_of_speech_and_awareness_of_its_meaning_are_different_conditions
    {A : Type}
    (sudden graspsMeaning : A → Prop)
    (first second : A)
    (unconsidered : sudden first ∧ ¬ graspsMeaning first)
    (understood : sudden second ∧ graspsMeaning second) :
    (∃ a, sudden a ∧ ¬ graspsMeaning a) ∧ ¬ (∀ a, sudden a → ¬ graspsMeaning a) := ⟨⟨first, unconsidered⟩, fun h => h second understood.1 understood.2⟩

/-- II-II.13.3, arg. 1. The objection appeals to Augustine’s definition of evil through injury and compares the effects on their respective objects. -/
theorem a_comparison_based_only_on_physical_damage_can_rank_homicide_above_injurious_speech
    {A : Type}
    (harmsMore graverByDamage : A → A → Prop)
    (homicide utterance : A)
    (physicalEffect : harmsMore homicide utterance)
    (measure : ∀ a b, harmsMore a b → graverByDamage a b) :
    graverByDamage homicide utterance := measure homicide utterance physicalEffect

/-- II-II.13.3, arg. 2. The objection compares perjury with a case of blasphemy without the same appeal to testimony. -/
theorem calling_god_as_a_witness_to_a_falsehood_gives_the_objection_a_distinct_feature_of_perjury
    {A : Type}
    (invokesDivineWitnessToFalsehood : A → Prop)
    (perjury utterance : A)
    (oath : invokesDivineWitnessToFalsehood perjury)
    (differentCase : ¬ invokesDivineWitnessToFalsehood utterance) :
    perjury ≠ utterance := fun h => differentCase (h ▸ oath)

/-- II-II.13.3, arg. 3. The objection invokes a Psalm gloss describing excuse of sin as the greatest vice and reads the superlative as unique. -/
theorem a_universal_reading_of_the_superlative_in_the_gloss_would_exclude_another_greatest_kind
    {A : Type}
    (absolutelyGreatest : A → Prop)
    (excuse utterance : A)
    (glossReading : absolutelyGreatest excuse)
    (distinct : utterance ≠ excuse)
    (uniqueness : ∀ a b, absolutelyGreatest a → absolutelyGreatest b → a = b) :
    ¬ absolutelyGreatest utterance := fun h => distinct (uniqueness utterance excuse h glossReading)

/-- II-II.13.3, s. c.. The opposing authority takes the gloss on Isaiah as comparing a specified other fault with blasphemy in respect of gravity. -/
theorem the_gloss_on_isaiah_supplies_a_general_comparison_of_faults_with_the_named_offense
    {A : Type}
    (otherFault : A → Prop)
    (lighterThan : A → A → Prop)
    (act blasphemy : A)
    (other : otherFault act)
    (gloss : ∀ a, otherFault a → lighterThan a blasphemy) :
    ∃ a, otherFault a ∧ lighterThan a blasphemy := ⟨act, other, gloss act other⟩

/-- II-II.13.3, ad 1. Aquinas distinguishes injury done to a neighbor from the object of an intended insult to divine honor, and assigns the two different places in his assessment. -/
theorem comparison_by_effect_and_comparison_by_intended_object_can_reverse_a_ranking
    {A : Type}
    (moreDamage graverObject : A → A → Prop)
    (homicide utterance : A)
    (consequence : moreDamage homicide utterance)
    (intentionalObject : graverObject utterance homicide)
    (asymmetry : ∀ a b, graverObject a b → ¬ graverObject b a) :
    moreDamage homicide utterance ∧ ¬ graverObject homicide utterance := ⟨consequence, asymmetry utterance homicide intentionalObject⟩

/-- II-II.13.3, ad 2. Aquinas distinguishes the perjurer’s false testimony from the further claim that God is a false witness. -/
theorem invoking_a_witness_to_false_words_does_not_entail_belief_that_the_witness_is_false
    {A : Type}
    (invokesWitnessToFalsehood believesGodFalse : A → Prop)
    (oath : A)
    (perjury : invokesWitnessToFalsehood oath)
    (expectsSilence : ¬ believesGodFalse oath) :
    ¬ (∀ a, invokesWitnessToFalsehood a → believesGodFalse a) := fun h => expectsSilence (h oath perjury)

/-- II-II.13.3, ad 3. The reply understands self-excuse as a further aggravating feature that can also attach to blasphemy. -/
theorem a_circumstance_that_aggravates_many_kinds_of_fault_is_not_an_alternative_kind_in_the_same_classification
    {A : Type}
    (blasphemy excusedByAgent aggravated : A → Prop)
    (act : A)
    (kindOfAct : blasphemy act)
    (evasion : excusedByAgent act)
    (circumstance : ∀ a, excusedByAgent a → aggravated a) :
    ∃ a, blasphemy a ∧ aggravated a := ⟨act, kindOfAct, circumstance act evasion⟩

/-- II-II.13.4, arg. 1. The objection treats anticipated and actually experienced consequences as differing only in strength and assumes an increasing deterrent effect. -/
theorem a_deterrence_model_increasing_with_felt_punishment_would_predict_greater_restraint
    {S : Type}
    (suffersMore moreRestrained : S → S → Prop)
    (present future : S)
    (comparison : suffersMore future present)
    (extrapolation : ∀ a b, suffersMore a b → moreRestrained a b) :
    moreRestrained future present := extrapolation future present comparison

/-- II-II.13.4, arg. 2. The objection joins the gravity of blasphemy to the theological premise that a final state does not acquire new merit or demerit. -/
theorem requiring_every_wrongful_utterance_to_acquire_new_demerit_would_exclude_it_in_the_final_state
    {A : Type}
    (wrongfulSpeech accruesDemerit : A → Prop)
    (futureAct : A)
    (finalState : ¬ accruesDemerit futureAct)
    (uniformRule : ∀ a, wrongfulSpeech a → accruesDemerit a) :
    ¬ wrongfulSpeech futureAct := fun h => finalState (uniformRule futureAct h)

/-- II-II.13.4, arg. 3. The objection interprets the fallen tree in Ecclesiastes as excluding all new expressions of a disposition after death. -/
theorem literal_invariance_after_death_would_exclude_a_later_expression_absent_from_earthly_life
    {E : Type}
    (presentInLife expressedAfterward : E → Prop)
    (expression : E)
    (earlier : ¬ presentInLife expression)
    (invariant : ∀ x, expressedAfterward x → presentInLife x) :
    ¬ expressedAfterward expression := fun h => earlier (invariant expression h)

/-- II-II.13.4, s. c.. The counterauthority reads Revelation 16 through a gloss connecting affliction with an adverse will toward the power causing it. -/
theorem the_gloss_on_revelation_reads_the_speakers_as_afflicted_and_still_expressing_hostility
    {P : Type}
    (experiencesAffliction speaksAgainst : P → Prop)
    (speaker : P)
    (apocalypse : experiencesAffliction speaker ∧ speaksAgainst speaker) :
    ¬ (∀ p, experiencesAffliction p → ¬ speaksAgainst p) := fun h => h speaker apocalypse.1 apocalypse.2

/-- II-II.13.4, ad 1. Aquinas distinguishes earthly deterrence by a punishment one hopes to avoid from the final state as he conceives it. -/
theorem deterrence_by_a_consequence_requires_the_agent_to_regard_avoidance_as_possible
    {P : Type}
    (expectsEscape deterredByProspect : P → Prop)
    (subjectOfCase : P)
    (finality : ¬ expectsEscape subjectOfCase)
    (deterrence : ∀ p, deterredByProspect p → expectsEscape p) :
    ¬ deterredByProspect subjectOfCase := fun h => finality (deterrence subjectOfCase h)

/-- II-II.13.4, ad 2. The reply places merit and demerit in the earthly state and distinguishes the later expression of an existing disposition. -/
theorem wrongful_expression_and_newly_acquired_demerit_are_distinct_when_the_state_of_meriting_has_ended
    {A : Type}
    (expressesIllWill inStateOfMerit newDemerit : A → Prop)
    (act : A)
    (expression : expressesIllWill act)
    (finality : ¬ inStateOfMerit act)
    (condition : ∀ a, newDemerit a → inStateOfMerit a) :
    ∃ a, expressesIllWill a ∧ ¬ newDemerit a := ⟨act, expression, fun h => finality (condition act h)⟩

/-- II-II.13.4, ad 3. The reply distinguishes the prior adverse disposition of will from the outward expression it can subsequently yield. -/
theorem a_disposition_present_before_death_can_supply_the_ground_for_a_later_expression
    {P : Type}
    (carriesDisposition canExpressLater : P → Prop)
    (person : P)
    (persistence : carriesDisposition person)
    (manifestation : ∀ p, carriesDisposition p → canExpressLater p) :
    ∃ p, carriesDisposition p ∧ canExpressLater p := ⟨person, persistence, manifestation person persistence⟩

end Aquinas.ObjectsOfInjuriousSpeechDisputed
