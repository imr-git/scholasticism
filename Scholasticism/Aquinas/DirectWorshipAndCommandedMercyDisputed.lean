import Scholasticism.Aquinas.WhenAnOmissionOccursAndHowContrarietyDiffersDisputed

namespace Aquinas.DirectWorshipAndCommandedMercyDisputed

/-- II-II.81.1, arg. 1. James 1 names the visit to the afflicted. Its human recipient defeats any claim that every work described as religious immediately serves God alone. -/
theorem the_visit_to_a_widow_identifies_a_human_recipient_in_the_work_james_describes_as_religion
    {A : Type}
    (namedAsReligious servesANeighbor : A → Prop)
    (visit : A)
    (james : namedAsReligious visit)
    (recipient : servesANeighbor visit) :
    ¬ (∀ a, namedAsReligious a → ¬ servesANeighbor a) := fun h => h visit james recipient

/-- II-II.81.1, arg. 2. Augustine reports that educated speakers use the term for duties owed to kin. The objector adduces a usage outside the proposed restriction. -/
theorem augustines_report_about_latin_usage_supplies_an_extended_use_for_duties_to_kin
    {U : Type}
    (usesWordForReligion concernsOnlyDivineWorship : U → Prop)
    (kinshipUsage : U)
    (usage : usesWordForReligion kinshipUsage)
    (meaning : ¬ concernsOnlyDivineWorship kinshipUsage) :
    ¬ (∀ u, usesWordForReligion u → concernsOnlyDivineWorship u) := fun h => meaning (h kinshipUsage usage)

/-- II-II.81.1, arg. 3. The objection passes from latria as service to the service commanded in Galatians 5. The scriptural instance establishes the wider extension of service. -/
theorem the_command_in_galatians_supplies_an_instance_of_service_to_another_person
    {P : Type}
    (serves : P → P → Prop)
    (disciple neighbor god : P)
    (galatians : serves disciple neighbor)
    (recipient : neighbor ≠ god) :
    ∃ p, serves disciple p ∧ p ≠ god := ⟨neighbor, galatians, recipient⟩

/-- II-II.81.1, arg. 4. Cato’s injunction uses colere of parents. The linguistic example shows why the verb alone cannot determine the recipient. -/
theorem catos_precept_to_honor_parents_exhibits_a_second_usage_of_the_verb_for_worship
    {P : Type}
    (calledColere : P → Prop)
    (parent god : P)
    (cato : calledColere parent)
    (difference : parent ≠ god) :
    ¬ (∀ p, calledColere p → p = god) := fun h => difference (h parent cato)

/-- II-II.81.1, arg. 5. The objector compares everyone in the state of salvation with those bound to a religious form of life. A worshipper outside that state of life distinguishes the two extensions. -/
theorem the_special_title_religious_is_narrower_than_subjection_to_god_in_the_state_of_salvation
    {P : Type}
    (subjectToGod holdsSpecialTitle : P → Prop)
    (layWorshipper : P)
    (submission : subjectToGod layWorshipper)
    (designation : ¬ holdsSpecialTitle layWorshipper) :
    ¬ (∀ p, subjectToGod p → holdsSpecialTitle p) := fun h => designation (h layWorshipper submission)

/-- II-II.81.1, s. c.. Aquinas quotes Cicero on ceremonial observance directed to the higher nature called divine. If the cited definition applies, the specified recipient has that character. -/
theorem ciceros_definition_places_the_ceremonial_service_in_relation_to_divine_nature
    {A P : Type}
    (isReligiousObservance : A → Prop)
    (recipient : A → P)
    (divineNature : P → Prop)
    (rite : A)
    (classification : isReligiousObservance rite)
    (cicero : ∀ a, isReligiousObservance a → divineNature (recipient a)) :
    ∃ p, p = recipient rite ∧ divineNature p := ⟨recipient rite, rfl, cicero rite classification⟩

/-- II-II.81.1, ad 1. In Aquinas’s example mercy elicits the visit to the afflicted. Religion commands it by referring the act to divine reverence. The two descriptions attach to the same visit. -/
theorem the_visit_in_james_can_be_elicited_by_mercy_and_directed_by_religion_in_one_and_the_same_act
    {A : Type}
    (succorsAfflicted referredToDivineReverence elicitedByMercy commandedByReligion : A → Prop)
    (visit : A)
    (aid : succorsAfflicted visit)
    (dedication : referredToDivineReverence visit)
    (immediate : ∀ a, succorsAfflicted a → elicitedByMercy a)
    (direction : ∀ a, referredToDivineReverence a → commandedByReligion a) :
    ∃ a, elicitedByMercy a ∧ commandedByReligion a := ⟨visit, immediate visit aid, direction visit dedication⟩

/-- II-II.81.1, ad 2. Augustine distinguishes a wider Latin usage from the more determinate sense. Aquinas can concede the kinship example while maintaining the restricted definition. -/
theorem the_extended_use_for_kin_is_compatible_with_a_strict_usage_reserved_for_divine_worship
    {U : Type}
    (extendedUse strictUse concernsDivineWorship : U → Prop)
    (kinship : U)
    (accepted : extendedUse kinship)
    (meaning : ¬ concernsDivineWorship kinship)
    (restriction : ∀ u, strictUse u → concernsDivineWorship u) :
    extendedUse kinship ∧ ¬ strictUse kinship := ⟨accepted, fun h => meaning (restriction kinship h)⟩

/-- II-II.81.1, ad 3. The reply distinguishes the relation of a servant to a particular lord. Aquinas grounds the particular service called latria in creation and supreme governance. -/
theorem the_creator_and_supreme_ruler_is_owed_service_under_a_distinctive_description
    {P : Type}
    (creator supremeRuler peculiarLordship dueLatria : P → Prop)
    (god : P)
    (origin : creator god)
    (governance : supremeRuler god)
    (ground : ∀ p, creator p → supremeRuler p → peculiarLordship p)
    (correlative : ∀ p, peculiarLordship p → dueLatria p) :
    dueLatria god := correlative god (ground god origin governance)

/-- II-II.81.1, ad 4. Aquinas ranges from cultivating land to honoring persons. The recipient’s distinctive excellence supplies the specific reason for divine honor. -/
theorem the_wider_uses_of_colere_do_not_assign_to_a_field_the_honor_owed_to_a_first_principle
    {P : Type}
    (calledCultivated firstPrinciple specialDivineHonor : P → Prop)
    (field : P)
    (agriculture : calledCultivated field)
    (created : ¬ firstPrinciple field)
    (ground : ∀ p, specialDivineHonor p → firstPrinciple p) :
    calledCultivated field ∧ ¬ specialDivineHonor field := ⟨agriculture, fun h => created (ground field h)⟩

/-- II-II.81.1, ad 5. The reply explains the distinctive name religious by analogy with the contemplative life. Occasional contemplation does not suffice for the corresponding special designation. -/
theorem dedicating_a_whole_life_to_contemplation_is_stronger_than_performing_a_contemplative_act
    {P : Type}
    (contemplates wholeLifeDedicated hasSpecialName : P → Prop)
    (occasional : P)
    (act : contemplates occasional)
    (duration : ¬ wholeLifeDedicated occasional)
    (title : ∀ p, hasSpecialName p → wholeLifeDedicated p) :
    contemplates occasional ∧ ¬ hasSpecialName occasional := ⟨act, fun h => duration (title occasional h)⟩

/-- II-II.81.2, arg. 1. The objector notes that reverence belongs to fear. Deducing identity with the gift requires that every disposition related to reverence be that gift. -/
theorem the_objection_from_the_gift_of_fear_identifies_dispositions_only_by_a_shared_reference_to_reverence
    {D : Type}
    (concernsReverence : D → Prop)
    (religion giftOfFear : D)
    (religiousAct : concernsReverence religion)
    (exclusivity : ∀ d, concernsReverence d → d = giftOfFear) :
    religion = giftOfFear := exclusivity religion religiousAct

/-- II-II.81.2, arg. 2. The objection contrasts service with a freely chosen habit. Its conclusion requires that obligatory service preclude voluntariness. -/
theorem the_servitude_objection_depends_on_excluding_what_is_owed_from_the_scope_of_choice
    {A : Type}
    (obligatoryService voluntary virtuous : A → Prop)
    (worship : A)
    (service : obligatoryService worship)
    (exclusion : ∀ a, obligatoryService a → ¬ voluntary a)
    (elective : ∀ a, virtuous a → voluntary a) :
    ¬ virtuous worship := fun h => exclusion worship service (elective worship h)

/-- II-II.81.2, arg. 3. The objector argues from particular ceremonial observances not dictated by natural reason. The inference requires a test at the level of each particular observance. -/
theorem the_ceremonial_objection_transfers_a_condition_on_the_general_precept_to_each_determinate_rite
    {A : Type}
    (naturallyDetermined actOfVirtue : A → Prop)
    (rite : A)
    (particular : ¬ naturallyDetermined rite)
    (demandingTest : ∀ a, actOfVirtue a → naturallyDetermined a) :
    ¬ actOfVirtue rite := fun h => particular (demandingTest rite h)

/-- II-II.81.2, s. c.. The contrary appeals to its inclusion among the preceding virtues. Using the class inclusion yields the classification as a virtue. -/
theorem the_preceding_classification_lists_religion_among_the_virtues_related_to_justice
    {D : Type}
    (alliedToJustice virtue : D → Prop)
    (religion : D)
    (enumeration : alliedToJustice religion)
    (inclusion : ∀ d, alliedToJustice d → virtue d) :
    virtue religion := inclusion religion enumeration

/-- II-II.81.2, ad 1. Aquinas assigns reverence itself to fear and the work done for that reverence to religion. A directed relation between two acts can hold while their descriptions differ. -/
theorem an_act_done_for_reverence_and_the_reverence_itself_can_stand_in_a_means_to_end_relation
    {A : Type}
    (forSakeOf : A → A → Prop)
    (actOfFear : A → Prop)
    (worship reverence : A)
    (direction : forSakeOf worship reverence)
    (fear : actOfFear reverence)
    (distinctActs : worship ≠ reverence) :
    ∃ a, forSakeOf worship a ∧ actOfFear a ∧ worship ≠ a := ⟨reverence, direction, fear, distinctActs⟩

/-- II-II.81.2, ad 2. Aquinas allows service that is both due and freely rendered. The same act then refutes the objection’s universal exclusion. -/
theorem a_duty_voluntarily_fulfilled_provides_a_counterexample_to_necessity_as_a_bar_to_free_service
    {A : Type}
    (obligatory voluntary : A → Prop)
    (freelyOfferedService : A)
    (owed : obligatory freelyOfferedService)
    (chosen : voluntary freelyOfferedService) :
    ¬ (∀ a, obligatory a → ¬ voluntary a) := fun h => h freelyOfferedService owed chosen

/-- II-II.81.2, ad 3. The reply locates the general precept in natural reason and the particular rite in divine or human institution. Two admissible forms illustrate why the general precept need not select one. -/
theorem a_general_duty_of_reverence_can_admit_a_choice_between_different_instituted_forms
    {R : Type}
    (fitsGeneralPrecept : R → Prop)
    (riteOne riteTwo : R)
    (first : fitsGeneralPrecept riteOne)
    (second : fitsGeneralPrecept riteTwo)
    (distinctForms : riteOne ≠ riteTwo) :
    ¬ (∀ r s, fitsGeneralPrecept r → fitsGeneralPrecept s → r = s) := fun h => distinctForms (h riteOne riteTwo first second)

end Aquinas.DirectWorshipAndCommandedMercyDisputed
