import Scholasticism.Aquinas.ShameConscienceAndTheMoralObjectOfRidiculeDisputed
import Scholasticism.Aquinas.JusticeAndCursing

namespace Aquinas.SpeechActsDivineJudgmentAndTheCreaturesNamedInScriptureDisputed

/-- II-II.76.1, arg. 1. The objector joins 2 Corinthians 13 on apostolic authority to the prohibition in Romans 12. That prohibition applies to utterances within its meaning. -/
theorem the_command_in_romans_depends_for_its_application_on_the_sense_given_to_cursing
    {A : Type}
    (prohibitedByPaul withinSense lawful : A → Prop)
    (utterance : A)
    (classification : withinSense utterance)
    (romans : ∀ a, withinSense a → prohibitedByPaul a)
    (authority : ∀ a, prohibitedByPaul a → ¬ lawful a) :
    ¬ lawful utterance := authority utterance (romans utterance classification)

/-- II-II.76.1, arg. 2. Daniel 3 supplies the obligation to bless God. James 3 supplies the objector’s incompatibility between such blessing and a malicious curse against a human person. -/
theorem the_second_objection_joins_daniels_call_to_bless_with_jamess_teaching_about_the_same_mouth
    {P : Type}
    (oughtBless mayCurseMaliciously : P → Prop)
    (speaker : P)
    (daniel : oughtBless speaker)
    (james : ∀ p, oughtBless p → ¬ mayCurseMaliciously p) :
    ¬ mayCurseMaliciously speaker := james speaker daniel

/-- II-II.76.1, arg. 3. The objection correctly invokes the duty to will the neighbor’s good but requires identifying every adverse utterance with a wish for harm. -/
theorem the_third_objection_treats_every_occurrence_of_adverse_words_as_wishing_the_evil_it_names
    {A : Type}
    (adverseWords wishesEvil charitable : A → Prop)
    (utterance : A)
    (words : adverseWords utterance)
    (identification : ∀ a, adverseWords a → wishesEvil a)
    (charity : ∀ a, charitable a → ¬ wishesEvil a) :
    ¬ charitable utterance := fun h => charity utterance h (identification utterance words)

/-- II-II.76.1, arg. 4. The objection reads Sirach 21 about cursing the devil, then transfers the prohibition to one’s neighbor. The ranking premise is needed for the inference. -/
theorem the_a_fortiori_argument_from_sirach_requires_a_comparison_between_its_two_targets
    {P : Type}
    (mayCurse : P → Prop)
    (devil human : P)
    (sirachAsRead : ¬ mayCurse devil)
    (strongerCase : mayCurse human → mayCurse devil) :
    ¬ mayCurse human := fun h => sirachAsRead (strongerCase h)

/-- II-II.76.1, arg. 5. The objector cites Numbers 23 and its gloss. Its argument concerns an act for which knowing the relevant disposition is treated as a necessary condition. -/
theorem the_gloss_on_numbers_blocks_judgment_where_the_intention_required_for_that_judgment_is_unknown
    {C : Type}
    (knowsDisposition warranted : C → Prop)
    (hiddenMatter : C)
    (ignorance : ¬ knowsDisposition hiddenMatter)
    (gloss : ∀ c, warranted c → knowsDisposition c) :
    ¬ warranted hiddenMatter := fun h => ignorance (gloss hiddenMatter h)

/-- II-II.76.1, s. c.. The contrary cites Deuteronomy 27 and Elisha in 2 Kings 2. Aquinas also allows the prophetic language to be read as prediction, which need not express ill will. -/
theorem the_examples_in_deuteronomy_and_kings_require_distinguishing_at_least_one_scriptural_use_from_a_malicious_wish
    {A : Type}
    (foretells wishesHarm : A → Prop)
    (warning : A)
    (propheticReading : foretells warning)
    (goodwill : ¬ wishesHarm warning) :
    ¬ (∀ a, foretells a → wishesHarm a) := Aquinas.JusticeAndCursing.predicting_an_evil_and_wishing_it_are_distinct_acts_of_speech foretells wishesHarm warning propheticReading goodwill

/-- II-II.76.1, ad 1. The reply restricts Paul’s prohibition to cursing as such, with intent to evil. Deliberately willing harm is incompatible with the theological virtue of charity. -/
theorem romans_twelve_is_read_as_forbidding_a_malicious_intention_toward_the_neighbor
    {A : Type}
    (willsHarm seeksNeighborsGood charitable : A → Prop)
    (act : A)
    (illWill : willsHarm act)
    (opposition : ∀ a, willsHarm a → ¬ seeksNeighborsGood a)
    (charity : ∀ a, charitable a → seeksNeighborsGood a) :
    ¬ charitable act := Aquinas.JusticeAndCursing.deliberately_willing_anothers_harm_conflicts_with_charitable_goodwill willsHarm seeksNeighborsGood charitable act illWill opposition charity

/-- II-II.76.1, ad 2. Aquinas explicitly refers this reply back to the preceding distinction. A warning that predicts a loss can lie outside a prohibition directed specifically at ill will. -/
theorem the_same_intentional_qualification_carries_over_to_the_objection_from_james
    {A : Type}
    (predictsLoss willsHarm withinProhibition : A → Prop)
    (warning : A)
    (prediction : predictsLoss warning)
    (goodwill : ¬ willsHarm warning)
    (restrictedSense : ∀ a, withinProhibition a → willsHarm a) :
    predictsLoss warning ∧ ¬ withinProhibition warning := ⟨prediction, fun h => goodwill (restrictedSense warning h)⟩

/-- II-II.76.1, ad 3. The reply distinguishes an immediate condition unwelcome to someone from the person’s good as the intended end. The two objects of willing are separable. -/
theorem an_unwelcome_condition_ordered_to_amendment_can_be_considered_under_a_good_without_willing_harm_as_such
    {A E : Type}
    (aimsAt : A → E → Prop)
    (act : A)
    (amendment harmAsSuch : E)
    (betterEnd : aimsAt act amendment)
    (noIllWill : ¬ aimsAt act harmAsSuch) :
    amendment ≠ harmAsSuch := fun h => noIllWill (h ▸ betterEnd)

/-- II-II.76.1, ad 4. Aquinas distinguishes the devil as creature from the fault in the creature. His reply reads Sirach as directing the same moral measure at a person guilty of the same fault. -/
theorem the_goodness_of_created_nature_and_the_blame_attaching_to_a_fault_are_distinct_respects
    {R : Type}
    (blameworthyAsSuch : R → Prop)
    (nature fault : R)
    (creation : ¬ blameworthyAsSuch nature)
    (wrong : blameworthyAsSuch fault) :
    nature ≠ fault := fun h => creation (h.symm ▸ wrong)

/-- II-II.76.1, ad 5. The reply distinguishes evidence of manifest conduct from judgment on a person’s final end. It does not treat those as the same object of knowledge. -/
theorem a_judgment_about_present_fault_does_not_supply_knowledge_of_final_reprobation
    {P : Type}
    (knownPresentFault knownFinalJudgment : P → Prop)
    (person : P)
    (currentEvidence : knownPresentFault person)
    (finalEnd : ¬ knownFinalJudgment person) :
    ¬ (∀ p, knownPresentFault p → knownFinalJudgment p) := fun h => finalEnd (h person currentEvidence)

/-- II-II.76.2, arg. 1. The objector denies guilt and punishment of an irrational creature in its own person. This excludes a direct personal punitive reading. -/
theorem inability_to_bear_personal_guilt_excludes_a_punitive_reading_directed_to_an_irrational_creature_itself
    {B : Type}
    (bearsGuilt liableAsAgent : B → Prop)
    (creature : B)
    (irrational : ¬ bearsGuilt creature)
    (personalLiability : ∀ b, liableAsAgent b → bearsGuilt b) :
    ¬ liableAsAgent creature := fun h => irrational (personalLiability creature h)

/-- II-II.76.2, arg. 2. The objection applies the distinction of nature and fault from the preceding reply to a nonrational creature. God’s creation is affirmed as good. -/
theorem the_objection_from_created_nature_excludes_blaming_something_merely_for_being_created
    {B : Type}
    (createdNature blameworthyAsCreated : B → Prop)
    (creature : B)
    (creation : createdNature creature)
    (goodness : ∀ b, createdNature b → ¬ blameworthyAsCreated b) :
    ¬ blameworthyAsCreated creature := goodness creature creation

/-- II-II.76.2, arg. 3. The objector takes Gregory’s alternatives about an existent or nonexistent day as covering a merely literal address. The reply supplies an associated human event. -/
theorem gregorys_objection_about_a_day_turns_on_treating_the_day_itself_as_the_only_object_of_the_words
    {T : Type}
    (pastTime ongoingTime addressSufficient : T → Prop)
    (day : T)
    (alternatives : pastTime day ∨ ongoingTime day)
    (absent : ∀ t, pastTime t → ¬ addressSufficient t)
    (presentTime : ∀ t, ongoingTime t → ¬ addressSufficient t) :
    ¬ addressSufficient day := alternatives.elim (absent day) (presentTime day)

/-- II-II.76.2, s. c.. The contrary cites Matthew 21 and Job 3. The body reads the fig tree under signification and a day by reference to the human life situated in it. -/
theorem matthews_fig_tree_and_jobs_day_exemplify_two_different_relations_between_a_named_creature_and_a_human_meaning
    {X M : Type}
    (meaningOf : X → M)
    (tree day : X)
    (sign timeOfLife : M)
    (matthew : meaningOf tree = sign)
    (job : meaningOf day = timeOfLife)
    (relation : sign ≠ timeOfLife) :
    tree ≠ day := fun h => relation (matthew.symm.trans ((congrArg meaningOf h).trans job))

/-- II-II.76.2, ad arg.. The native text gives one shared answer to the objections. For the locus interpretation, the earlier proof relates David’s naming the mountains to the human event there; the other grounds in the body concern use and signification. -/
theorem a_lament_naming_gilboa_can_be_understood_through_the_loss_associated_with_that_place
    {L E : Type}
    (siteOf : E → L)
    (lamented : E → Prop)
    (associatesWithLament : L → Prop)
    (event : E)
    (place : L)
    (occurrence : siteOf event = place)
    (loss : lamented event)
    (reading : ∀ e, lamented e → associatesWithLament (siteOf e)) :
    associatesWithLament place := Aquinas.JusticeAndCursing.the_biblical_reference_to_a_place_can_concern_what_happened_there siteOf lamented associatesWithLament event place occurrence loss reading

end Aquinas.SpeechActsDivineJudgmentAndTheCreaturesNamedInScriptureDisputed
