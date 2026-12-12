import Scholasticism.Aquinas.SourcesObjectsAndActsOfWisdomDisputed

namespace Aquinas.DegreesOfWisdomAndTheWorkOfPeaceDisputed

/-- II-II.45.4, arg. 1. The objection contrasts Jeremiah’s warning against boasting in wisdom with Paul on the testimony of conscience and infers that wisdom can accompany mortal fault. -/
theorem the_objection_from_jeremiah_assumes_every_gift_incompatible_with_mortal_fault_is_a_proper_ground_for_boasting
    {H : Type}
    (incompatibleWithMortal properGroundForBoast : H → Prop)
    (wisdom : H)
    (jeremiah : ¬ properGroundForBoast wisdom)
    (generalization : ∀ h, incompatibleWithMortal h → properGroundForBoast h) :
    ¬ incompatibleWithMortal wisdom := fun h => jeremiah (generalization wisdom h)

/-- II-II.45.4, arg. 2. The objection points to persons holding truth in unrighteousness. The inference to a gift in them depends on identifying that knowledge with the wisdom in question. -/
theorem the_argument_from_romans_requires_knowledge_of_divine_truth_to_be_sufficient_for_wisdom_as_gift
    {P : Type}
    (knowsDivineTruth unjust wisdomAsGift : P → Prop)
    (agent : P)
    (romans : knowsDivineTruth agent ∧ unjust agent)
    (sufficiency : ∀ p, knowsDivineTruth p → wisdomAsGift p) :
    ∃ p, wisdomAsGift p ∧ unjust p := ⟨agent, sufficiency agent romans.1, romans.2⟩

/-- II-II.45.4, arg. 3. The objector takes Augustine’s unique role for charity as implying that no distinct gift can also distinguish the conditions of persons. -/
theorem augustines_claim_for_charity_excludes_other_gifts_as_marks_only_if_distinct_gifts_cannot_depend_on_it
    {H : Type}
    (distinguishes : H → Prop)
    (wisdom charity : H)
    (distinct : wisdom ≠ charity)
    (exclusiveReading : ∀ h, distinguishes h → h = charity) :
    ¬ distinguishes wisdom := fun h => distinct (exclusiveReading wisdom h)

/-- II-II.45.4, s. c.. The contrary authority reads Wisdom 1 as denying the indwelling of wisdom under subjection to sin. -/
theorem wisdom_ones_description_excludes_the_gift_from_the_state_to_which_the_text_opposes_it
    {P : Type}
    (subjectToSin harborsWisdom : P → Prop)
    (person : P)
    (condition : subjectToSin person)
    (scripture : ∀ p, subjectToSin p → ¬ harborsWisdom p) :
    ¬ harborsWisdom person := scripture person condition

/-- II-II.45.4, ad 1. The reply distinguishes human or worldly wisdom as a ground of boasting from divine wisdom received as a gift, comparing Jeremiah with First Corinthians 1. -/
theorem jeremiahs_prohibition_and_pauls_language_of_glory_can_concern_distinct_grounds
    {W : Type}
    (properObjectOfGlory : W → Prop)
    (humanWisdom divineGift : W)
    (jeremiah : ¬ properObjectOfGlory humanWisdom)
    (paul : properObjectOfGlory divineGift) :
    humanWisdom ≠ divineGift := fun h => jeremiah (h.symm ▸ paul)

/-- II-II.45.4, ad 2. Aquinas grants that inquiry can yield cognitive knowledge in a person in mortal fault. The gift’s dependence on charity rules out identifying those two states. -/
theorem studied_knowledge_can_remain_in_someone_who_lacks_the_gift_dependent_on_charity
    {P : Type}
    (learned wisdom affinity charity mortalFault : P → Prop)
    (person : P)
    (study : learned person)
    (fault : mortalFault person)
    (connaturality : ∀ p, wisdom p → affinity p)
    (source : ∀ p, affinity p → charity p)
    (opposition : ∀ p, mortalFault p → ¬ charity p) :
    learned person ∧ ¬ wisdom person := ⟨study, fun gift => Aquinas.CharityAndWisdom.a_judgment_requiring_charitable_affinity_is_incompatible_with_loss_of_charity wisdom affinity charity mortalFault person gift connaturality source opposition fault⟩

/-- II-II.45.4, ad 3. The reply preserves the distinction between wisdom and charity and takes the presupposition of charity to make wisdom a derivative mark of it. -/
theorem a_distinct_gift_can_mark_charitys_presence_if_it_presupposes_charity
    {P : Type}
    (wisdom charity excludedState : P → Prop)
    (dependence : ∀ p, wisdom p → charity p)
    (distinction : ∀ p, charity p → ¬ excludedState p) :
    ∀ p, wisdom p → ¬ excludedState p := fun p h => distinction p (dependence p h)

/-- II-II.45.5, arg. 1. The objection takes First Corinthians 2 as reserving the hearing of wisdom to the perfect and makes that capacity necessary for any possession of the gift. -/
theorem the_objection_from_wisdom_spoken_among_the_perfect_treats_hearing_mysteries_as_a_condition_of_any_possession_of_wisdom
    {P : Type}
    (hasGrace perfect hearsMysteries hasWisdom : P → Prop)
    (beginner : P)
    (grace : hasGrace beginner)
    (beginnerStatus : ¬ perfect beginner)
    (corinthians : ∀ p, hearsMysteries p → perfect p)
    (inference : ∀ p, hasWisdom p → hearsMysteries p) :
    ∃ p, hasGrace p ∧ ¬ hasWisdom p := ⟨beginner, grace, fun h => beginnerStatus (corinthians beginner (inference beginner h))⟩

/-- II-II.45.5, arg. 2. The objection combines the work of ordering with the restriction of government of others to prelates, treating authority over others as necessary to wisdom. -/
theorem the_objection_takes_judgment_in_wisdom_to_require_authority_to_judge_other_persons
    {P : Type}
    (hasGrace holdsOffice judgesOthers hasWisdom : P → Prop)
    (member : P)
    (grace : hasGrace member)
    (ordinary : ¬ holdsOffice member)
    (officeRule : ∀ p, judgesOthers p → holdsOffice p)
    (definitionReading : ∀ p, hasWisdom p → judgesOthers p) :
    hasGrace member ∧ ¬ hasWisdom member := ⟨grace, fun h => ordinary (officeRule member (definitionReading member h))⟩

/-- II-II.45.5, arg. 3. The objection appeals to a baptized person unable to exercise reason and treats inability to exercise judgment as absence of the gift. -/
theorem the_objection_from_impeded_reasoning_requires_present_exercise_to_be_necessary_for_possession_of_the_gift
    {P : Type}
    (hasGrace exercisesJudgment hasWisdom : P → Prop)
    (baptizedPerson : P)
    (grace : hasGrace baptizedPerson)
    (impediment : ¬ exercisesJudgment baptizedPerson)
    (actualism : ∀ p, hasWisdom p → exercisesJudgment p) :
    hasGrace baptizedPerson ∧ ¬ hasWisdom baptizedPerson := ⟨grace, fun h => impediment (actualism baptizedPerson h)⟩

/-- II-II.45.5, s. c.. The contrary argument joins divine love of those who love God to the text that connects divine love and wisdom dwelling with a person. -/
theorem proverbs_eight_and_wisdom_seven_connect_love_of_god_and_the_indwelling_of_wisdom_in_the_contrary_argument
    {P : Type}
    (hasCharity lovedByGod indwellingWisdom : P → Prop)
    (proverbs : ∀ p, hasCharity p → lovedByGod p)
    (wisdomText : ∀ p, lovedByGod p → indwellingWisdom p) :
    ∀ p, hasCharity p → indwellingWisdom p := fun p h => wisdomText p (proverbs p h)

/-- II-II.45.5, ad 1. Aquinas restricts First Corinthians 2 to higher mysteries. The earlier distinction between sufficient personal judgment and the capacity to teach those mysteries applies. -/
theorem pauls_speech_of_hidden_mysteries_does_not_identify_personal_spiritual_direction_with_a_public_teaching_gift
    {P : Type}
    (sufficientJudgment teachesMysteries : P → Prop)
    (person : P)
    (guidance : sufficientJudgment person)
    (distribution : ¬ teachesMysteries person) :
    ¬ (∀ p, sufficientJudgment p → teachesMysteries p) := Aquinas.CharityAndWisdom.wisdom_sufficient_for_ones_salvation_is_distinct_from_a_teaching_gift sufficientJudgment teachesMysteries person guidance distribution

/-- II-II.45.5, ad 2. The reply distinguishes directing oneself and judging others, appealing to Dionysius on the former responsibility. -/
theorem a_person_can_be_responsible_for_their_own_conduct_without_holding_office_over_others
    {P : Type}
    (directsOwn mayJudgeOthers holdsOffice : P → Prop)
    (person : P)
    (selfDirection : directsOwn person)
    (noOffice : ¬ holdsOffice person)
    (jurisdiction : ∀ p, mayJudgeOthers p → holdsOffice p) :
    directsOwn person ∧ ¬ mayJudgeOthers person := ⟨selfDirection, fun h => noOffice (jurisdiction person h)⟩

/-- II-II.45.5, ad 3. Aquinas compares a baptized child and a baptized person whose use of reason is impeded. In his account an obstacle to present exercise need not remove the habit. -/
theorem a_habit_can_remain_present_despite_a_bodily_impediment_to_its_current_exercise
    {P : Type}
    (hasHabit impeded usesReason expressesWisdom : P → Prop)
    (person : P)
    (gift : hasHabit person)
    (obstacle : impeded person)
    (bodilyCondition : ∀ p, impeded p → ¬ usesReason p)
    (expression : ∀ p, expressesWisdom p → usesReason p) :
    hasHabit person ∧ ¬ expressesWisdom person := ⟨gift, fun h => bodilyCondition person obstacle (expression person h)⟩

/-- II-II.45.6, arg. 1. The objection joins the Psalms on peace for lovers of the law with Romans 5 and 8 on charity and adoption, seeking a single attribution to charity. -/
theorem the_objection_from_charity_links_the_possession_of_peace_and_the_spirit_of_adoption_to_the_same_gift
    {H : Type}
    (associatedWithPeace associatedWithAdoption soleAttribution : H → Prop)
    (charity : H)
    (psalm : associatedWithPeace charity)
    (romans : associatedWithAdoption charity)
    (uniqueness : ∀ h, associatedWithPeace h → associatedWithAdoption h → soleAttribution h) :
    soleAttribution charity := uniqueness charity psalm romans

/-- II-II.45.6, arg. 2. The objection reads Wisdom 7 on friendship with God as placing charity immediately after wisdom and takes a near effect to manifest its cause more directly. -/
theorem the_objection_from_wisdom_seven_gives_charity_priority_if_it_is_wisdoms_more_immediate_effect
    {E : Type}
    (nearer manifestsBetter : E → E → Prop)
    (charitableLove peace : E)
    (readingOfEffects : nearer charitableLove peace)
    (proximateSign : ∀ x y, nearer x y → manifestsBetter x y) :
    manifestsBetter charitableLove peace := proximateSign charitableLove peace readingOfEffects

/-- II-II.45.6, arg. 3. James lists peace alongside several marks of wisdom. The objection assumes list membership is sufficient for equal standing in identifying the corresponding beatitude. -/
theorem the_objection_from_james_requires_all_listed_features_of_wisdom_to_have_equal_status_as_its_end
    {E : Type}
    (inList : E → Prop)
    (rank : E → E → Prop)
    (peace modesty : E)
    (james : inList peace ∧ inList modesty)
    (equalStanding : ∀ x y, inList x → inList y → rank x y) :
    rank peace modesty ∧ rank modesty peace := ⟨equalStanding peace modesty james.1 james.2, equalStanding modesty peace james.2 james.1⟩

/-- II-II.45.6, s. c.. The opposing authority interprets Matthew’s peacemakers by reference to interior movements responsive to reason and connects that order to wisdom. -/
theorem augustines_description_of_the_peacemaker_connects_the_beatitude_to_reason_ordering_the_movements_of_the_person
    {P : Type}
    (makesPeace passionsInOrder manifestsWisdom : P → Prop)
    (augustine : ∀ p, makesPeace p → passionsInOrder p)
    (order : ∀ p, passionsInOrder p → manifestsWisdom p) :
    ∀ p, makesPeace p → manifestsWisdom p := fun p h => order p (augustine p h)

/-- II-II.45.6, ad 1. The reply distinguishes having peace through charity and making it by wisdom’s work of ordering. The earlier conclusion supplies the latter relation. -/
theorem wisdoms_ordering_can_explain_making_peace_while_charity_explains_the_possession_of_peace
    {P S : Type}
    (wise hasCharity hasPeace : P → Prop)
    (restoresOrder makesPeace : P → S → Prop)
    (person : P)
    (situation : S)
    (wisdom : wise person)
    (ordering : restoresOrder person situation)
    (orderOfPeace : ∀ p s, wise p → restoresOrder p s → makesPeace p s)
    (love : hasCharity person)
    (possession : ∀ p, hasCharity p → hasPeace p) :
    makesPeace person situation ∧ hasPeace person := ⟨Aquinas.CharityAndWisdom.wisdom_can_contribute_to_peace_by_bringing_acts_under_due_order wise restoresOrder makesPeace person situation wisdom ordering orderOfPeace, possession person love⟩

/-- II-II.45.6, ad 2. Aquinas reads the Wisdom text of uncreated wisdom giving charity. Infused wisdom can then follow from charity without reversing that first relation. -/
theorem the_order_from_uncreated_wisdom_through_charity_to_wisdom_as_gift_distinguishes_two_senses_of_wisdom
    {G : Type}
    (priorTo : G → G → Prop)
    (uncreated charity infused : G)
    (source : priorTo uncreated charity)
    (effect : priorTo charity infused)
    (transitive : ∀ x y z, priorTo x y → priorTo y z → priorTo x z)
    (irreflexive : ∀ x, ¬ priorTo x x) :
    uncreated ≠ infused := fun h => irreflexive infused (h ▸ transitive uncreated charity infused source effect)

/-- II-II.45.6, ad 3. The reply lets the removal of evil precede moderation, teachability and service to others. James’s naming of purity first does not displace peace as the intended end of ordering. -/
theorem the_removal_of_disorder_can_begin_a_sequence_which_reaches_peace_as_its_end
    {E : Type}
    (beforeEffect : E → E → Prop)
    (finalEffect : E → Prop)
    (purity moderation peace : E)
    (beginning : beforeEffect purity moderation)
    (means : beforeEffect moderation peace)
    (endOfOrder : finalEffect peace)
    (sequence : ∀ x y z, beforeEffect x y → beforeEffect y z → beforeEffect x z) :
    beforeEffect purity peace ∧ finalEffect peace := ⟨sequence purity moderation peace beginning means, endOfOrder⟩

end Aquinas.DegreesOfWisdomAndTheWorkOfPeaceDisputed
