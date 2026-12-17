import Scholasticism.Aquinas.GoodCounselOrdinaryAndExceptionalJudgmentDisputed
import Scholasticism.Aquinas.PrudenceGiftOfCounsel

namespace Aquinas.DivineCounselAndTheBeatitudeOfMercyDisputed

/-- II-II.52.1, arg. 1. The objection treats virtue’s sufficiency for inquiry as leaving no respect in which a gift could assist. -/
theorem the_objection_from_eubulias_sufficiency_excludes_further_aid_only_under_an_unrestricted_claim_of_sufficiency
    {A : Type}
    (whollyProvided needsGift : A → Prop)
    (deliberation : A)
    (sufficiency : whollyProvided deliberation)
    (exclusion : ∀ a, whollyProvided a → ¬ needsGift a) :
    ¬ needsGift deliberation := exclusion deliberation sufficiency

/-- II-II.52.1, arg. 2. The objector takes the particular attribution to Simon in First Maccabees as distinguishing him from another recipient of the Spirit and treats that capacity as the whole gift. -/
theorem simons_special_ability_to_give_counsel_would_exclude_a_common_gift_only_if_the_two_abilities_were_identical
    {P : Type}
    (hasSpirit givesCounsel : P → Prop)
    (otherRecipient : P)
    (particularDistribution : hasSpirit otherRecipient ∧ ¬ givesCounsel otherRecipient) :
    ¬ (∀ p, hasSpirit p → givesCounsel p) := fun h => particularDistribution.2 (h otherRecipient particularDistribution.1)

/-- II-II.52.1, arg. 3. The objection connects divine adoption to the Spirit’s direction and assumes direction displaces counsel in the subject. -/
theorem the_objection_from_romans_assumes_being_led_excludes_all_deliberation_in_the_person_led
    {P : Type}
    (adopted ledBySpirit deliberates : P → Prop)
    (romans : ∀ p, adopted p → ledBySpirit p)
    (exclusion : ∀ p, ledBySpirit p → ¬ deliberates p) :
    ∀ p, adopted p → ¬ deliberates p := fun p h => exclusion p (romans p h)

/-- II-II.52.1, s. c.. The contrary cites Isaiah 11. Its two explicit names supply distinct entries under the interpretation of the passage as naming gifts. -/
theorem isaiahs_naming_of_the_spirit_of_counsel_and_fortitude_supplies_two_members_of_the_gift_list
    {H : Type}
    (namedByIsaiah gift : H → Prop)
    (counsel fortitude : H)
    (isaiah : namedByIsaiah counsel ∧ namedByIsaiah fortitude)
    (distinct : counsel ≠ fortitude)
    (reading : ∀ h, namedByIsaiah h → gift h) :
    ∃ x y, x ≠ y ∧ gift x ∧ gift y := ⟨counsel, fortitude, distinct, reading counsel isaiah.1, reading fortitude isaiah.2⟩

/-- II-II.52.1, ad 1. Wisdom 9 speaks of uncertain human foresight. Aquinas premises that God comprehends the contingent particulars beyond human reason’s grasp. -/
theorem human_practical_knowledge_can_have_a_limit_where_a_more_comprehensive_counsel_can_provide_direction
    {C : Type}
    (humanKnows divineKnows practical : C → Prop)
    (caseInPoint : C)
    (limit : practical caseInPoint ∧ ¬ humanKnows caseInPoint)
    (theologicalPremise : ∀ c, practical c → divineKnows c) :
    ∃ c, divineKnows c ∧ ¬ humanKnows c := ⟨caseInPoint, theologicalPremise caseInPoint limit.1, limit.2⟩

/-- II-II.52.1, ad 2. Aquinas distinguishes the gift concerning what is necessary for salvation from the special grace of advising another person. -/
theorem common_reception_of_needed_counsel_does_not_entail_a_universal_call_to_advise_others
    {P : Type}
    (holy receivesNeededCounsel advisesOthers : P → Prop)
    (recipient : P)
    (reception : ∀ p, holy p → receivesNeededCounsel p)
    (included : holy recipient)
    (limitedOffice : ¬ advisesOthers recipient) :
    receivesNeededCounsel recipient ∧ ¬ (∀ p, holy p → advisesOthers p) := ⟨reception recipient included, fun h => limitedOffice (h recipient included)⟩

/-- II-II.52.1, ad 3. The reply reads Romans through the agent’s rational mode and preserved free choice. The article’s earlier conclusion supplies the act of counseling under that direction. -/
theorem the_spirits_guidance_can_take_effect_through_the_rational_agents_own_deliberation
    {P : Type}
    (rational movedBySpirit counselsUnderGuidance : P → Prop)
    (person : P)
    (agent : rational person)
    (motion : movedBySpirit person)
    (creaturelyMode : ∀ p, rational p → movedBySpirit p → counselsUnderGuidance p) :
    counselsUnderGuidance person := Aquinas.PrudenceGiftOfCounsel.divine_guidance_can_move_a_rational_agent_through_its_own_inquiry rational movedBySpirit counselsUnderGuidance person agent motion creaturelyMode

/-- II-II.52.2, arg. 1. The objection appeals to Dionysius’s account of the highest point of a lower order and identifies command as the highest act of prudence. -/
theorem the_objection_from_the_order_of_acts_assumes_the_name_of_a_higher_gift_must_be_the_name_of_the_highest_human_act
    {A : Type}
    (nameOfGift : A)
    (counsel command : A)
    (rankReading : nameOfGift = command)
    (distinction : counsel ≠ command) :
    nameOfGift ≠ counsel := fun h => distinction (h.symm.trans rankReading)

/-- II-II.52.2, arg. 2. The objector invokes the gift of knowledge’s practical reach and assumes uniqueness of the assisting gift. -/
theorem the_assistance_of_knowledge_excludes_counsel_only_if_a_virtue_can_receive_assistance_from_only_one_gift
    {H : Type}
    (helpsPrudence : H → Prop)
    (knowledge counsel : H)
    (knowledgeAssists : helpsPrudence knowledge)
    (uniqueness : ∀ x y, helpsPrudence x → helpsPrudence y → x = y)
    (different : knowledge ≠ counsel) :
    ¬ helpsPrudence counsel := fun h => different (uniqueness knowledge counsel knowledgeAssists h)

/-- II-II.52.2, arg. 3. The objection contrasts prudence directing with the gift receiving direction and treats the two as mutually exclusive. -/
theorem the_objection_from_active_direction_treats_receiving_direction_as_incompatible_with_its_exercise
    {P : Type}
    (receivesDirection directs : P → Prop)
    (person : P)
    (reception : receivesDirection person)
    (incompatibility : ∀ p, receivesDirection p → ¬ directs p) :
    ¬ directs person := incompatibility person reception

/-- II-II.52.2, s. c.. The opposing reasoning gives a common object for the gift and the virtue, supplying one specific ground for their correspondence. -/
theorem the_gift_of_counsel_and_prudence_share_a_field_in_actions_ordered_to_an_end
    {A E : Type}
    (serves : A → E → Prop)
    (consideredByGift consideredByPrudence : A → Prop)
    (action : A)
    (endGood : E)
    (practicalOrder : serves action endGood)
    (giftRange : ∀ a e, serves a e → consideredByGift a)
    (virtueRange : ∀ a e, serves a e → consideredByPrudence a) :
    ∃ a, consideredByGift a ∧ consideredByPrudence a := ⟨action, giftRange action endGood practicalOrder, virtueRange action endGood practicalOrder⟩

/-- II-II.52.2, ad 1. Aquinas distinguishes giving a directive judgment from receiving another’s counsel, supplying a receptive description for the latter role. -/
theorem naming_the_gift_by_received_counsel_can_reflect_the_point_of_view_of_the_person_being_moved
    {P : Type}
    (counsels : P → P → Prop)
    (giver receiver : P)
    (giftRelation : counsels giver receiver)
    (asymmetry : ¬ counsels receiver giver) :
    counsels giver receiver ∧ giver ≠ receiver := ⟨giftRelation, fun h => asymmetry (h ▸ giftRelation)⟩

/-- II-II.52.2, ad 2. The distinction between extension and direct relation removes the uniqueness premise of the objection. -/
theorem indirect_assistance_from_knowledge_can_coexist_with_the_direct_correspondence_of_counsel
    {H : Type}
    (assists directlyCorresponds : H → Prop)
    (knowledge counsel : H)
    (extension : assists knowledge ∧ ¬ directlyCorresponds knowledge)
    (counselOffice : directlyCorresponds counsel)
    (relation : ∀ h, directlyCorresponds h → assists h) :
    assists knowledge ∧ assists counsel ∧ knowledge ≠ counsel := ⟨extension.1, relation counsel counselOffice, fun h => extension.2 (h ▸ counselOffice)⟩

/-- II-II.52.2, ad 3. The reply invokes a moved mover. A chain through the same intermediate mind places it in both the receiving and the directing relation. -/
theorem a_recipient_of_divine_direction_can_in_turn_direct_another_person
    {P : Type}
    (directs : P → P → Prop)
    (divineSource person neighbor : P)
    (guidance : directs divineSource person)
    (receivedCapacity : ∀ p, directs divineSource p → directs p neighbor) :
    ∃ p, directs divineSource p ∧ directs p neighbor := ⟨person, guidance, receivedCapacity person guidance⟩

/-- II-II.52.3, arg. 1. The objector makes absence of any action serving an end follow from beatitude and then uses the practical scope of counsel. -/
theorem the_objection_from_possessing_the_end_assumes_there_is_no_further_act_ordered_to_any_end
    {P : Type}
    (blessed hasActForEnd receivesCounsel : P → Prop)
    (person : P)
    (fulfillment : blessed person)
    (exclusion : ∀ p, blessed p → ¬ hasActForEnd p)
    (practical : ∀ p, receivesCounsel p → hasActForEnd p) :
    ¬ receivesCounsel person := fun h => exclusion person fulfillment (practical person h)

/-- II-II.52.3, arg. 2. The objection treats the condition of the wayfarer’s deliberation as necessary in glory. -/
theorem removal_of_anxious_doubt_would_exclude_counsel_only_if_every_exercise_of_the_gift_required_it
    {P : Type}
    (anxiousDoubt receivesCounsel : P → Prop)
    (blessed : P)
    (stateOfGlory : ¬ anxiousDoubt blessed)
    (restriction : ∀ p, receivesCounsel p → anxiousDoubt p) :
    ¬ receivesCounsel blessed := fun h => stateOfGlory (restriction blessed h)

/-- II-II.52.3, arg. 3. The objector joins First John on likeness to Romans on God’s lack of a counselor and assumes the property carries over in the same respect. -/
theorem the_objection_from_divine_likeness_requires_transferring_the_absence_of_any_counselor_to_the_blessed
    {P : Type}
    (like : P → P → Prop)
    (receivesCounsel : P → Prop)
    (god blessed : P)
    (john : like blessed god)
    (romans : ¬ receivesCounsel god)
    (transfer : ∀ x y, like x y → ¬ receivesCounsel y → ¬ receivesCounsel x) :
    ¬ receivesCounsel blessed := transfer blessed god john romans

/-- II-II.52.3, s. c.. The contrary takes Gregory’s description of the nations’ causes considered in the heavenly court as an instance of counsel in glory. -/
theorem gregory_describes_a_case_of_counsel_in_the_heavenly_court
    {A : Type}
    (heavenly counsel : A → Prop)
    (deliberation : A)
    (gregory : heavenly deliberation ∧ counsel deliberation) :
    ¬ (∀ a, heavenly a → ¬ counsel a) := fun h => h deliberation gregory.1 gregory.2

/-- II-II.52.3, ad 1. Aquinas gives praise as proceeding from possession of the end and adds the ministry of angels and prayers of saints for others. The formal example concerns this second relation. -/
theorem attainment_of_the_end_by_one_person_leaves_room_for_ministry_concerning_another_persons_attainment
    {P : Type}
    (possessesEnd : P → Prop)
    (helpsTowardEnd : P → P → Prop)
    (saint wayfarer : P)
    (attainment : possessesEnd saint)
    (ministry : helpsTowardEnd saint wayfarer)
    (stillOnWay : ¬ possessesEnd wayfarer) :
    ∃ p q, p ≠ q ∧ possessesEnd p ∧ helpsTowardEnd p q := ⟨saint, wayfarer, fun h => stillOnWay (h ▸ attainment), attainment, ministry⟩

/-- II-II.52.3, ad 2. The reply compares different acts in the two states. The earlier theorem of the gifts applies when earthly matter is instantiated by prior anxious doubt. -/
theorem continuing_receptivity_in_glory_can_outlast_the_earthly_doubt_preceding_the_wayfarers_inquiry
    {P : Type}
    (subjectToGod followsSpirit anxiousDoubt : P → Prop)
    (blessed : P)
    (consummation : subjectToGod blessed)
    (direction : ∀ x, subjectToGod x → followsSpirit x)
    (change : ¬ anxiousDoubt blessed) :
    followsSpirit blessed ∧ ¬ anxiousDoubt blessed := Aquinas.MoralGifts.the_essence_of_a_gift_remains_in_glory subjectToGod followsSpirit anxiousDoubt blessed consummation direction change

/-- II-II.52.3, ad 3. Aquinas locates counsel in God as giver and in the saints as received, preserving the asymmetry of the theological account. -/
theorem god_as_giver_and_the_blessed_as_recipients_can_stand_in_one_relation_without_exchanging_its_direction
    {P : Type}
    (givesCounsel : P → P → Prop)
    (god saint : P)
    (gift : givesCounsel god saint)
    (divineIndependence : ∀ x, ¬ givesCounsel x god) :
    givesCounsel god saint ∧ ¬ givesCounsel saint god ∧ god ≠ saint := ⟨gift, divineIndependence saint, fun h => divineIndependence god (h ▸ gift)⟩

/-- II-II.52.4, arg. 1. The objection moves from counsel directing all virtuous acts to equal correspondence with every beatitude. Two guided acts with different relations to the end exhibit the additional premise this inference requires. -/
theorem the_universal_reach_of_counsel_leaves_open_a_difference_in_practical_priority
    {A : Type}
    (virtuous guided especiallyUseful : A → Prop)
    (mercy otherAct : A)
    (rangeOfCounsel : ∀ a, virtuous a → guided a)
    (acts : virtuous mercy ∧ virtuous otherAct)
    (priority : especiallyUseful mercy ∧ ¬ especiallyUseful otherAct) :
    ¬ (∀ a b, guided a → guided b → (especiallyUseful a ↔ especiallyUseful b)) := fun h => priority.2 ((h mercy otherAct (rangeOfCounsel mercy acts.1) (rangeOfCounsel otherAct acts.2)).1 priority.1)

/-- II-II.52.4, arg. 2. The argument compares James on mercy and Matthew on voluntary poverty using the narrower sense of an evangelical counsel. -/
theorem restricting_counsel_to_optional_perfection_would_exclude_any_necessary_work_of_mercy
    {A : Type}
    (necessary underCounsel : A → Prop)
    (mercy : A)
    (jamesReading : necessary mercy)
    (restriction : ∀ a, underCounsel a → ¬ necessary a) :
    ¬ underCounsel mercy := fun h => restriction mercy h jamesReading

/-- II-II.52.4, arg. 3. The objector uses an omission in the list in Galatians under a requirement of explicit naming for every such correspondence. -/
theorem the_argument_from_the_list_of_fruits_requires_an_explicit_separate_name_for_every_corresponding_gift
    {H : Type}
    (explicitlyNamedFruit correspondsToBeatitude : H → Prop)
    (counsel : H)
    (omission : ¬ explicitlyNamedFruit counsel)
    (requirement : ∀ h, correspondsToBeatitude h → explicitlyNamedFruit h) :
    ¬ correspondsToBeatitude counsel := fun h => omission (requirement counsel h)

/-- II-II.52.4, s. c.. The opposing reading of the Sermon on the Mount assigns two acts of mercy a remedial relation which counsel may direct. -/
theorem augustines_reading_of_the_merciful_points_to_two_operations_forgiving_and_giving
    {A : Type}
    (remedy counselDirects : A → Prop)
    (forgiving giving : A)
    (augustine : remedy forgiving ∧ remedy giving)
    (guidance : ∀ a, remedy a → counselDirects a) :
    counselDirects forgiving ∧ counselDirects giving := ⟨guidance forgiving augustine.1, guidance giving augustine.2⟩

/-- II-II.52.4, ad 1. The reply points back to the body’s account of mercy as especially useful for the end, compatible with the general range of counsel. -/
theorem directing_all_virtuous_acts_does_not_by_itself_rule_out_a_distinctive_correspondence_with_mercy
    {A : Type}
    (virtuous guided especiallyUseful : A → Prop)
    (mercy otherAct : A)
    (guidance : ∀ a, virtuous a → guided a)
    (acts : virtuous mercy ∧ virtuous otherAct)
    (contrastInUse : especiallyUseful mercy ∧ ¬ especiallyUseful otherAct) :
    guided mercy ∧ guided otherAct ∧ mercy ≠ otherAct := ⟨guidance mercy acts.1, guidance otherAct acts.2, fun h => contrastInUse.2 (h ▸ contrastInUse.1)⟩

/-- II-II.52.4, ad 2. The reply distinguishes the gift from an optional evangelical counsel and notes that some acts of mercy may go beyond necessity. -/
theorem the_gift_of_counsel_can_direct_both_required_and_optional_works_serving_the_end
    {A : Type}
    (servesEnd necessary directed : A → Prop)
    (requiredAid additionalAid : A)
    (cases : servesEnd requiredAid ∧ servesEnd additionalAid)
    (obligations : necessary requiredAid ∧ ¬ necessary additionalAid)
    (scope : ∀ a, servesEnd a → directed a) :
    (∃ a, directed a ∧ necessary a) ∧ (∃ a, directed a ∧ ¬ necessary a) := ⟨⟨requiredAid, scope requiredAid cases.1, obligations.1⟩, ⟨additionalAid, scope additionalAid cases.2, obligations.2⟩⟩

/-- II-II.52.4, ad 3. The reply relates the fruits of goodness and kindness to operations which counsel directs. It distinguishes an operation’s fruit from the directing cognition. -/
theorem a_fruit_can_belong_to_the_merciful_operation_directed_by_counsel_without_naming_the_cognitive_act
    {A F : Type}
    (directs : A → A → Prop)
    (fruitOf : F → A → Prop)
    (counsel compassionateAct : A)
    (kindness : F)
    (orderOfActs : directs counsel compassionateAct)
    (galatians : fruitOf kindness compassionateAct)
    (differentGround : ¬ fruitOf kindness counsel) :
    ∃ a, directs counsel a ∧ fruitOf kindness a ∧ a ≠ counsel := ⟨compassionateAct, orderOfActs, galatians, fun h => differentGround (h ▸ galatians)⟩

end Aquinas.DivineCounselAndTheBeatitudeOfMercyDisputed
