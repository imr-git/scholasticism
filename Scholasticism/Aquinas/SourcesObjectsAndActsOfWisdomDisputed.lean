import Scholasticism.Aquinas.TheModeAndOrderOfNeighborLoveDisputed
import Scholasticism.Aquinas.CharityAndWisdom

namespace Aquinas.SourcesObjectsAndActsOfWisdomDisputed

/-- II-II.45.1, arg. 1. The objection compares Augustine on virtue’s good use with James’s earthly wisdom. Taking the latter as a gift under the same description yields inconsistency. -/
theorem the_objection_from_james_requires_every_use_of_the_word_wisdom_to_name_the_same_holy_gift
    {H : Type}
    (calledWisdom gift usedForEvil : H → Prop)
    (earthly : H)
    (james : calledWisdom earthly ∧ usedForEvil earthly)
    (divineGift : ∀ h, gift h → ¬ usedForEvil h) :
    ¬ (∀ h, calledWisdom h → gift h) := fun all => divineGift earthly (all earthly james.1) james.2

/-- II-II.45.1, arg. 2. The objector assigns natural knowledge of God to acquired wisdom and supernatural knowledge to faith, then treats those alternatives as exhausting wisdom. -/
theorem the_objection_from_augustines_knowledge_of_divine_things_requires_an_exhaustive_division_between_acquired_virtue_and_faith
    {H : Type}
    (divineKnowledge acquired faith virtue : H → Prop)
    (wisdom : H)
    (augustine : divineKnowledge wisdom)
    (alternatives : ∀ h, divineKnowledge h → acquired h ∨ faith h)
    (naturalWisdom : ∀ h, acquired h → virtue h)
    (theologicalFaith : ∀ h, faith h → virtue h) :
    virtue wisdom := (alternatives wisdom augustine).elim (naturalWisdom wisdom) (theologicalFaith wisdom)

/-- II-II.45.1, arg. 3. The objection contrasts the wording fear of the Lord with the Septuagint’s piety and takes the predication as strict identity, which would exclude counting distinct gifts. -/
theorem the_objection_from_the_versions_of_job_reads_piety_or_fear_is_wisdom_as_identity_of_gifts
    {H : Type}
    (wisdom piety : H)
    (countedSeparately : H → H → Prop)
    (identityReading : wisdom = piety)
    (distinctEntries : ∀ x y, countedSeparately x y → x ≠ y) :
    ¬ countedSeparately wisdom piety := fun h => distinctEntries wisdom piety h identityReading

/-- II-II.45.1, s. c.. The opposing authority gives the Spirit of wisdom and understanding in Isaiah 11. The proof states the inference under that reading of the list. -/
theorem isaiah_eleven_supplies_a_scriptural_enumeration_of_wisdom_among_the_gifts_of_the_spirit
    {H : Type}
    (namedInIsaiah countedAsGift : H → Prop)
    (wisdom : H)
    (isaiah : namedInIsaiah wisdom)
    (interpretation : ∀ h, namedInIsaiah h → countedAsGift h) :
    countedAsGift wisdom := interpretation wisdom isaiah

/-- II-II.45.1, ad 1. Aquinas distinguishes excellence relative to an end from wisdom without qualification. James’s lower uses and Jeremiah’s wise in doing evil describe the former. -/
theorem skill_in_pursuing_a_misordered_end_is_compatible_with_failure_of_wisdom_about_the_final_good
    {P E : Type}
    (skilledToward : P → E → Prop)
    (dueEnd : E → Prop)
    (wiseWithoutQualification : P → Prop)
    (agent : P)
    (ultimateForAgent : E)
    (successInKind : skilledToward agent ultimateForAgent)
    (badEnd : ¬ dueEnd ultimateForAgent)
    (wisdom : ∀ p, wiseWithoutQualification p → skilledToward p ultimateForAgent → dueEnd ultimateForAgent) :
    skilledToward agent ultimateForAgent ∧ ¬ wiseWithoutQualification agent := ⟨successInKind, fun h => badEnd (wisdom agent h successInKind)⟩

/-- II-II.45.1, ad 2. The reply distinguishes divine truth assented to by faith from judgment by that truth and from wisdom acquired by study. The proof selects the presupposition of faith for such judgment. -/
theorem the_gift_of_judgment_can_presuppose_assent_without_being_identified_with_the_acquired_study_of_its_subject
    {P : Type}
    (possessesGift judgesByDivineTruth assentsToTruth : P → Prop)
    (giftAct : ∀ p, possessesGift p → judgesByDivineTruth p)
    (knowsItsGround : ∀ p, judgesByDivineTruth p → assentsToTruth p) :
    ∀ p, possessesGift p → assentsToTruth p := fun p h => knowsItsGround p (giftAct p h)

/-- II-II.45.1, ad 3. Aquinas reads Job through the relation of manifestation. Worship can show a right judgment about divine things, as outward profession can manifest faith. -/
theorem piety_and_fear_can_manifest_the_same_judgment_without_becoming_identical_gifts
    {A J : Type}
    (manifests : A → J → Prop)
    (piety fear : A)
    (judgment : J)
    (piousSign : manifests piety judgment)
    (reverentSign : manifests fear judgment)
    (distinctSigns : piety ≠ fear) :
    ¬ (∀ x y j, manifests x j → manifests y j → x = y) := fun h => distinctSigns (h piety fear judgment piousSign reverentSign)

/-- II-II.45.2, arg. 1. The objection reads Augustine’s formulation as identity of the habits and moves charity’s subject in the will across that identity. -/
theorem identifying_wisdom_with_charity_would_transfer_charitys_subject_to_wisdom
    {H F : Type}
    (subjectOf : H → F)
    (wisdom charity : H)
    (will intellect : F)
    (identityReading : wisdom = charity)
    (charitySeat : subjectOf charity = will)
    (faculties : will ≠ intellect) :
    subjectOf wisdom ≠ intellect := fun h => faculties (charitySeat.symm.trans (identityReading ▸ h))

/-- II-II.45.2, arg. 2. The objection takes the phrase sapida scientia as an etymology, reads taste affectively, and treats the source of that taste as the seat of wisdom. -/
theorem the_objection_from_taste_transfers_a_latin_derivation_to_the_psychological_subject_of_wisdom
    {H : Type}
    (namedForTaste affectiveSeat : H → Prop)
    (wisdom : H)
    (latinDerivation : namedForTaste wisdom)
    (seatRule : ∀ h, namedForTaste h → affectiveSeat h) :
    affectiveSeat wisdom := seatRule wisdom latinDerivation

/-- II-II.45.2, arg. 3. The objection supposes the gift of understanding perfects the faculty in every relevant respect, so that no further gift is needed in it. -/
theorem the_objection_from_understanding_requires_one_gift_to_exhaust_all_operations_of_intellect
    {H : Type}
    (intellectuallyReceived neededAlongsideUnderstanding : H → Prop)
    (wisdom : H)
    (oneSuffices : ∀ h, intellectuallyReceived h → ¬ neededAlongsideUnderstanding h)
    (furtherGift : neededAlongsideUnderstanding wisdom) :
    ¬ intellectuallyReceived wisdom := fun h => oneSuffices wisdom h furtherGift

/-- II-II.45.2, s. c.. The opposing argument uses Gregory’s opposition of wisdom and folly and the claim that corresponding contrary dispositions have the same faculty as subject. -/
theorem gregorys_contrast_with_folly_assigns_wisdom_to_intellect_when_contraries_share_a_subject
    {H F : Type}
    (seat : H → F)
    (opposed : H → H → Prop)
    (wisdom folly : H)
    (intellect : F)
    (gregory : opposed wisdom folly)
    (seatOfFolly : seat folly = intellect)
    (contraries : ∀ x y, opposed x y → seat x = seat y) :
    seat wisdom = intellect := (contraries wisdom folly gregory).trans seatOfFolly

/-- II-II.45.2, ad 1. The reply takes Augustine to refer to the cause of wisdom. The main proof moves from love through affinity to the act of judgment. -/
theorem the_role_of_charity_as_cause_of_connatural_judgment_explains_the_affective_language_ascribed_to_augustine
    {P : Type}
    (lovesGod hasAffinity judgesThroughAffinity : P → Prop)
    (person : P)
    (charity : lovesGod person)
    (union : ∀ p, lovesGod p → hasAffinity p)
    (judgment : ∀ p, hasAffinity p → judgesThroughAffinity p) :
    hasAffinity person ∧ judgesThroughAffinity person := Aquinas.CharityAndWisdom.love_can_cause_a_connatural_judgment_whose_act_is_intellectual lovesGod hasAffinity judgesThroughAffinity person charity union judgment

/-- II-II.45.2, ad 2. Aquinas questions the derivation of the verse from a Latin play on wisdom and taste because it does not hold in Greek. He tentatively suggests reputation as a better reading. -/
theorem a_latin_wordplay_absent_in_greek_cannot_by_itself_establish_a_reading_independent_of_the_language
    {L : Type}
    (supportsWordplay : L → Prop)
    (latin greek : L)
    (latinUsage : supportsWordplay latin)
    (greekUsage : ¬ supportsWordplay greek) :
    supportsWordplay latin ∧ ¬ (∀ language, supportsWordplay language) := ⟨latinUsage, fun h => greekUsage (h greek)⟩

/-- II-II.45.2, ad 3. The reply assigns apprehension to understanding, and judgment by divine rules to wisdom. One faculty therefore need not be served by a single gift. -/
theorem one_intellect_can_house_distinct_gifts_if_apprehension_and_judgment_are_distinct_acts
    {H A : Type}
    (perfects : H → A)
    (understanding wisdom : H)
    (apprehension judgment : A)
    (perception : perfects understanding = apprehension)
    (evaluation : perfects wisdom = judgment)
    (distinctActs : apprehension ≠ judgment) :
    understanding ≠ wisdom := fun h => distinctActs (perception.symm.trans ((congrArg perfects h).trans evaluation))

/-- II-II.45.3, arg. 1. The objection supposes the restriction of acquired intellectual wisdom to speculation transfers to a more excellent gift. -/
theorem the_objection_from_the_excellence_of_gift_wisdom_assumes_that_a_higher_wisdom_retains_the_restriction_to_speculation
    {H : Type}
    (higher : H → H → Prop)
    (speculativeOnly : H → Prop)
    (gift acquired : H)
    (priority : higher gift acquired)
    (restriction : speculativeOnly acquired)
    (transfer : ∀ x y, higher x y → speculativeOnly y → speculativeOnly x) :
    speculativeOnly gift := transfer gift acquired priority restriction

/-- II-II.45.3, arg. 2. The objection contrasts eternal divine objects and contingent actions and assumes a rule for contingent acts must itself be contingent. -/
theorem the_objection_from_contingency_requires_the_object_contemplated_and_the_deed_directed_to_share_the_same_modality
    {R : Type}
    (eternal contingent directsAction : R → Prop)
    (divineRule : R)
    (source : eternal divineRule)
    (opposition : ∀ r, eternal r → ¬ contingent r)
    (assimilation : ∀ r, directsAction r → contingent r) :
    ¬ directsAction divineRule := fun h => opposition divineRule source (assimilation divineRule h)

/-- II-II.45.3, arg. 3. The objector joins Gregory on burdens of action to Wisdom 8 on the sweetness of wisdom and assumes every practical direction bears the same burden. -/
theorem the_objection_from_wisdoms_sweetness_treats_the_burden_of_action_as_belonging_to_its_directing_rule
    {H : Type}
    (freeOfBitterness burdensome practical : H → Prop)
    (wisdom : H)
    (wisdomText : freeOfBitterness wisdom)
    (gregoryReading : ∀ h, practical h → burdensome h)
    (opposingTerms : ∀ h, freeOfBitterness h → ¬ burdensome h) :
    ¬ practical wisdom := fun h => opposingTerms wisdom wisdomText (gregoryReading wisdom h)

/-- II-II.45.3, s. c.. Colossians 4 directs conduct toward outsiders under wisdom, giving the opposing argument a case of a practical application. -/
theorem pauls_instruction_to_walk_in_wisdom_supplies_an_instance_of_wisdom_in_conduct
    {A : Type}
    (conductTowardOthers directedByWisdom : A → Prop)
    (walk : A)
    (socialAct : conductTowardOthers walk)
    (colossians : directedByWisdom walk) :
    ∃ a, conductTowardOthers a ∧ directedByWisdom a := ⟨walk, socialAct, colossians⟩

/-- II-II.45.3, ad 1. The reply uses a principle in the Book of Causes concerning a higher power’s wider scope. It supplements inclusion with a practical case to distinguish wider from identical scope. -/
theorem a_more_extensive_capacity_can_include_direction_of_action_in_addition_to_contemplation
    {A : Type}
    (inAcquiredScope inGiftScope practical : A → Prop)
    (deed : A)
    (inclusion : ∀ a, inAcquiredScope a → inGiftScope a)
    (extra : inGiftScope deed ∧ practical deed)
    (restricted : ∀ a, inAcquiredScope a → ¬ practical a) :
    (∀ a, inAcquiredScope a → inGiftScope a) ∧ (∃ a, inGiftScope a ∧ ¬ inAcquiredScope a) := ⟨inclusion, deed, extra.1, fun h => restricted deed h extra.2⟩

/-- II-II.45.3, ad 2. The reply distinguishes the rule from what it regulates. Applying the previous proof of practical direction gives a rule for this particular contingent deed. -/
theorem a_necessary_divine_rule_can_supply_a_judgment_about_a_contingent_deed_without_transferring_its_modality
    {R A : Type}
    (necessaryRule : R → Prop)
    (appliesTo directs : R → A → Prop)
    (contingent : A → Prop)
    (divineRule : R)
    (deed : A)
    (necessity : necessaryRule divineRule)
    (application : appliesTo divineRule deed)
    (judgment : ∀ r a, necessaryRule r → appliesTo r a → directs r a)
    (mutableMatter : contingent deed) :
    contingent deed ∧ (∃ r, necessaryRule r ∧ directs r deed) := ⟨mutableMatter, Aquinas.CharityAndWisdom.wisdom_can_direct_a_human_act_by_a_divine_rule necessaryRule appliesTo directs divineRule deed necessity application judgment⟩

/-- II-II.45.3, ad 3. The reply distinguishes knowing the principle in itself from comparing a deed to the principle, allowing both acts to belong to wisdom in an order. -/
theorem contemplation_can_precede_the_application_of_the_same_principle_to_an_act
    {A : Type}
    (priorTo : A → A → Prop)
    (belongsToWisdom : A → Prop)
    (contemplation direction : A)
    (first : priorTo contemplation direction)
    (both : belongsToWisdom contemplation ∧ belongsToWisdom direction)
    (strict : ∀ a, ¬ priorTo a a) :
    belongsToWisdom direction ∧ contemplation ≠ direction := ⟨both.2, fun h => strict direction (h ▸ first)⟩

end Aquinas.SourcesObjectsAndActsOfWisdomDisputed
