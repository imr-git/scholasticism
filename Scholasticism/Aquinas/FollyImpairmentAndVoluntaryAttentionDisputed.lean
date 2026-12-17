import Scholasticism.Aquinas.DegreesOfWisdomAndTheWorkOfPeaceDisputed
import Scholasticism.Aquinas.CharityAndFolly

namespace Aquinas.FollyImpairmentAndVoluntaryAttentionDisputed

/-- II-II.46.1, arg. 1. The objection treats insipientia as confined to divine matters and stultitia as extending further, then relies on the uniqueness of the direct contrary. -/
theorem the_first_objection_distinguishes_two_terms_for_defective_judgment_by_their_alleged_range
    {H : Type}
    (directContrary : H → Prop)
    (insipience folly : H)
    (exclusivity : ∀ x y, directContrary x → directContrary y → x = y)
    (former : directContrary insipience)
    (distinctScope : insipience ≠ folly) :
    ¬ directContrary folly := fun h => distinctScope (exclusivity insipience folly former h)

/-- II-II.46.1, arg. 2. The objection invokes First Corinthians 3 on becoming a fool in order to become wise and excludes a transition from one proper contrary to the other under its proposed rule. -/
theorem the_objection_from_becoming_a_fool_requires_the_path_and_the_contrary_to_be_taken_under_the_same_description
    {H : Type}
    (pathTo opposed : H → H → Prop)
    (folly wisdom : H)
    (paulReading : pathTo folly wisdom)
    (exclusion : ∀ x y, opposed x y → ¬ pathTo x y) :
    ¬ opposed folly wisdom := fun h => exclusion folly wisdom h paulReading

/-- II-II.46.1, arg. 3. The objection reads two prophetic passages as making wisdom cause folly and treats that causal relation as excluding contrariety. -/
theorem the_objection_from_jeremiah_and_isaiah_treats_the_wisdom_that_deceives_as_the_wisdom_opposed_to_folly
    {H : Type}
    (givesRiseTo contrary : H → H → Prop)
    (wisdom folly : H)
    (propheticReading : givesRiseTo wisdom folly)
    (excludes : ∀ x y, contrary x y → ¬ givesRiseTo x y) :
    ¬ contrary wisdom folly := fun h => excludes wisdom folly h propheticReading

/-- II-II.46.1, arg. 4. Both authorities speak of someone unmoved by an insult. The objection assumes that one visible response identifies the same inward disposition. -/
theorem the_objection_from_isidore_and_gregory_requires_outward_unresponsiveness_to_have_a_single_inward_explanation
    {H R : Type}
    (response : H → R)
    (notDisturbed : R)
    (folly wisdom : H)
    (isidore : response folly = notDisturbed)
    (gregory : response wisdom = notDisturbed)
    (identifies : ∀ x y, response x = response y → x = y) :
    folly = wisdom := identifies folly wisdom (isidore.trans gregory.symm)

/-- II-II.46.1, s. c.. The opposing authority identifies folly as that against which the gift is given. Its interpretation supplies the judgment of opposition. -/
theorem gregory_assigns_the_gift_of_wisdom_as_a_remedy_for_folly
    {H : Type}
    (givenAgainst opposedTo : H → H → Prop)
    (wisdom folly : H)
    (gregory : givenAgainst wisdom folly)
    (medicinalReading : ∀ x y, givenAgainst x y → opposedTo x y) :
    opposedTo wisdom folly := medicinalReading wisdom folly gregory

/-- II-II.46.1, ad 1. Aquinas locates folly especially in defective judgment according to the highest cause, distinguishing the isolated mistake in a small matter. -/
theorem a_minor_mistake_does_not_entail_the_defect_in_judgment_about_the_highest_cause_relevant_here
    {P : Type}
    (errsInMinor lacksHighestJudgment follyInQuestion : P → Prop)
    (person : P)
    (limitedError : errsInMinor person)
    (soundAtHighest : ¬ lacksHighestJudgment person)
    (formalDefect : ∀ p, follyInQuestion p → lacksHighestJudgment p) :
    errsInMinor person ∧ ¬ follyInQuestion person := ⟨limitedError, fun h => soundAtHighest (formalDefect person h)⟩

/-- II-II.46.1, ad 2. The reply restricts Paul’s commendation to becoming foolish by a worldly measure. Aquinas’s earlier distinction between skill at an end and true wisdom clarifies the different measures. -/
theorem what_counts_as_folly_by_a_worldly_end_can_leave_the_person_ordered_toward_the_true_final_good
    {P : Type}
    (renouncesEarthlyEnd calledWorldlyFool directsToHighestGood : P → Prop)
    (learner : P)
    (conversion : renouncesEarthlyEnd learner)
    (worldlyMeasure : ∀ p, renouncesEarthlyEnd p → calledWorldlyFool p)
    (divineDirection : directsToHighestGood learner) :
    ∃ p, calledWorldlyFool p ∧ directsToHighestGood p := ⟨learner, worldlyMeasure learner conversion, divineDirection⟩

/-- II-II.46.1, ad 3. The reply reads the wisdom criticized in Jeremiah and Isaiah in light of Paul’s opposition between worldly wisdom and judgment before God. -/
theorem the_deceiving_wisdom_of_the_prophetic_texts_can_be_worldly_wisdom_without_being_right_judgment_by_divine_truth
    {H : Type}
    (worldly misjudgesDivine giftWisdom : H → Prop)
    (skill : H)
    (prophets : worldly skill ∧ misjudgesDivine skill)
    (divineMeasure : ∀ h, giftWisdom h → ¬ misjudgesDivine h) :
    worldly skill ∧ ¬ giftWisdom skill := ⟨prophets.1, fun h => divineMeasure skill h prophets.2⟩

/-- II-II.46.1, ad 4. One person judges worldly slights of little importance, another cannot recognize the slight. The outward response cannot alone identify the underlying reason. -/
theorem failure_to_react_to_an_insult_can_have_different_explanations_in_two_people
    {P : Type}
    (unmoved recognizesInsult : P → Prop)
    (discerning impaired : P)
    (worldlyDetachment : unmoved discerning ∧ recognizesInsult discerning)
    (impairedPerception : unmoved impaired ∧ ¬ recognizesInsult impaired) :
    unmoved discerning ∧ unmoved impaired ∧ discerning ≠ impaired := ⟨worldlyDetachment.1, impairedPerception.1, fun h => impairedPerception.2 (h ▸ worldlyDetachment.2)⟩

/-- II-II.46.2, arg. 1. The objection takes a naturally occurring intellectual impairment and the principle that a defect arising solely from nature is not culpable. -/
theorem one_unchosen_natural_impairment_is_sufficient_to_refute_the_claim_that_all_such_impairments_are_faults
    {P : Type}
    (impaired whollyNatural culpable : P → Prop)
    (person : P)
    (caseOfNature : impaired person ∧ whollyNatural person)
    (distinction : ∀ p, whollyNatural p → ¬ culpable p) :
    ¬ (∀ p, impaired p → culpable p) := fun h => distinction person caseOfNature.2 (h person caseOfNature.1)

/-- II-II.46.2, arg. 2. The objection invokes Augustine’s criterion and denies that the relevant condition is voluntary, which the reply will distinguish by its source. -/
theorem augustines_requirement_of_voluntariness_excludes_fault_when_the_relevant_condition_is_wholly_involuntary
    {A : Type}
    (voluntary culpable : A → Prop)
    (impairment : A)
    (involuntary : ¬ voluntary impairment)
    (augustine : ∀ a, culpable a → voluntary a) :
    ¬ culpable impairment := fun h => involuntary (augustine impairment h)

/-- II-II.46.2, arg. 3. The objection claims there is no applicable precept and argues from the requirement of opposition to a divine precept. -/
theorem denying_any_opposed_precept_would_remove_one_necessary_condition_of_culpability
    {A C : Type}
    (culpable : A → Prop)
    (opposedTo : A → C → Prop)
    (episode : A)
    (absence : ∀ c, ¬ opposedTo episode c)
    (condition : ∀ a, culpable a → ∃ c, opposedTo a c) :
    ¬ culpable episode := fun h => let ⟨c, hOpp⟩ := condition episode h; absence c hOpp

/-- II-II.46.2, s. c.. Proverbs 1 is cited for the loss of the foolish, interpreted by the contrary argument under the principle it states connecting this loss to sin. -/
theorem the_opposing_argument_reads_the_loss_described_by_proverbs_as_a_consequence_bearing_on_fault
    {P : Type}
    (incursLossThroughFolly culpable : P → Prop)
    (person : P)
    (proverbs : incursLossThroughFolly person)
    (interpretivePremise : ∀ p, incursLossThroughFolly p → culpable p) :
    culpable person := interpretivePremise person proverbs

/-- II-II.46.2, ad 1. Aquinas refers back to the response. Its result preserves the reality of an unchosen impairment and excludes assigning moral blame on that ground. -/
theorem the_answer_to_the_natural_case_follows_from_the_earlier_distinction_of_impairment_and_voluntary_fault
    {P : Type}
    (impaired voluntary culpable : P → Prop)
    (person : P)
    (nature : impaired person)
    (unchosen : ¬ voluntary person)
    (attribution : ∀ p, culpable p → voluntary p) :
    impaired person ∧ ¬ culpable person := Aquinas.CharityAndFolly.a_natural_impairment_need_not_be_a_voluntary_fault impaired voluntary culpable person nature unchosen attribution

/-- II-II.46.2, ad 2. The reply distinguishes a chosen source of distraction from its unwished consequence, explaining why absence of a direct desire for impairment is insufficient by itself. -/
theorem willing_an_activity_that_diverts_attention_can_differ_from_willing_the_resulting_impairment_as_an_end
    {P : Type}
    (choosesDistraction wantsImpairment indirectlyVoluntary : P → Prop)
    (person : P)
    (choice : choosesDistraction person)
    (otherAim : ¬ wantsImpairment person)
    (causation : ∀ p, choosesDistraction p → indirectlyVoluntary p) :
    indirectlyVoluntary person ∧ ¬ wantsImpairment person := ⟨causation person choice, otherAim⟩

/-- II-II.46.2, ad 3. The reply recalls the precepts on contemplation of truth under knowledge and understanding and assigns the culpable neglect to the contrary of such a precept. -/
theorem the_precepts_concerning_attention_to_truth_supply_a_relevant_class_of_commands
    {C : Type}
    (directsToTruth opposedByVoluntaryNeglect : C → Prop)
    (precept : C)
    (earlierQuestion : directsToTruth precept)
    (opposition : ∀ c, directsToTruth c → opposedByVoluntaryNeglect c) :
    ∃ c, opposedByVoluntaryNeglect c := ⟨precept, opposition precept earlierQuestion⟩

/-- II-II.46.3, arg. 1. The objection argues from missing terminology in Gregory’s list and treats explicit naming as necessary for a derivative fault. -/
theorem absence_of_the_name_folly_from_gregorys_list_excludes_the_relation_only_if_every_effect_is_named_verbatim
    {V : Type}
    (namedInList flowsFromVice : V → Prop)
    (folly : V)
    (omission : ¬ namedInList folly)
    (completeness : ∀ v, flowsFromVice v → namedInList v) :
    ¬ flowsFromVice folly := fun h => omission (completeness folly h)

/-- II-II.46.3, arg. 2. The objection reads First Corinthians 3 together with Gregory on duplicity and treats a feature of worldly wisdom as a cause of spiritual folly. -/
theorem the_objection_from_the_worlds_wisdom_reads_pauls_predication_as_a_causal_claim
    {H : Type}
    (featureOfWorldlyWisdom causesFolly : H → Prop)
    (duplicity : H)
    (gregory : featureOfWorldlyWisdom duplicity)
    (causalReading : ∀ h, featureOfWorldlyWisdom h → causesFolly h) :
    causesFolly duplicity := causalReading duplicity gregory

/-- II-II.46.3, arg. 3. The objector appeals to an impairment caused by intense anger and takes it as decisive for the question about the source of the moral vice. -/
theorem the_objection_from_anger_treats_impairment_due_to_bodily_disturbance_as_evidence_of_the_same_primary_source
    {V : Type}
    (causesDisturbance principalForMoralFolly : V → Prop)
    (anger : V)
    (instanceOfImpairment : causesDisturbance anger)
    (proposedInference : ∀ v, causesDisturbance v → principalForMoralFolly v) :
    principalForMoralFolly anger := proposedInference anger instanceOfImpairment

/-- II-II.46.3, s. c.. The contrary citation presents a particular relation between pursuit of pleasure and a lack of recognition of where it leads. -/
theorem the_opposing_argument_reads_proverbs_seven_as_associating_absorption_by_desire_with_failure_of_judgment
    {P : Type}
    (pursuesPleasure failsToDiscern : P → Prop)
    (youth : P)
    (proverbs : pursuesPleasure youth ∧ failsToDiscern youth) :
    ∃ p, pursuesPleasure p ∧ failsToDiscern p := ⟨youth, proverbs⟩

/-- II-II.46.3, ad 1. Aquinas reads hatred of God and despair of the future life as two expressions of disaffection toward God and divine gifts. -/
theorem two_effects_named_by_gregory_can_fall_under_folly_without_the_general_name_appearing_as_an_additional_entry
    {V : Type}
    (listed fallsUnderFolly : V → Prop)
    (aversion despair : V)
    (gregory : listed aversion ∧ listed despair)
    (division : fallsUnderFolly aversion ∧ fallsUnderFolly despair)
    (distinct : aversion ≠ despair) :
    ∃ x y, x ≠ y ∧ (listed x ∧ fallsUnderFolly x) ∧ (listed y ∧ fallsUnderFolly y) := ⟨aversion, despair, distinct, ⟨gregory.1, division.1⟩, ⟨gregory.2, division.2⟩⟩

/-- II-II.46.3, ad 2. Aquinas reads Paul’s worldly wisdom is folly as essential predication. If the same state is designated, it cannot as such be an earlier causal source of itself. -/
theorem an_essential_predication_does_not_make_the_subject_a_cause_of_itself
    {H : Type}
    (priorSource : H → H → Prop)
    (worldlyWisdom follyBeforeGod : H)
    (sameState : worldlyWisdom = follyBeforeGod)
    (strictCausation : ∀ x, ¬ priorSource x x) :
    ¬ priorSource worldlyWisdom follyBeforeGod := fun h => strictCausation follyBeforeGod (sameState ▸ h)

/-- II-II.46.3, ad 3. The reply recalls anger’s bodily effects and distinguishes them from absorption of attention. The earlier proof of disturbed judgment supplies the bodily branch. -/
theorem the_passions_account_of_anger_allows_a_bodily_impediment_to_judgment_to_be_distinguished_from_voluntary_inattention
    {P : Type}
    (disturbed sensoryImpediment judgesFreely : P → Prop)
    (person : P)
    (passion : disturbed person)
    (organs : ∀ p, disturbed p → sensoryImpediment p)
    (judgmentRule : ∀ p, judgesFreely p → ¬ sensoryImpediment p) :
    ¬ judgesFreely person := Aquinas.MoralAngerEffects.anger_can_disturb_judgment_indirectly disturbed sensoryImpediment judgesFreely person passion organs judgmentRule

end Aquinas.FollyImpairmentAndVoluntaryAttentionDisputed
