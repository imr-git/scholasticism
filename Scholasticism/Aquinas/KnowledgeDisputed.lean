import Scholasticism.Aquinas.UnderstandingAndJudgmentDisputed
import Scholasticism.Aquinas.FaithKnowledge

namespace Aquinas.KnowledgeDisputed

/-- II-II.9.1, arg. 1. The objection applies the Aristotelian description of demonstration and assumes it exhausts every kind of scientific judgment. -/
theorem limiting_science_to_the_effect_of_a_natural_demonstration_would_exclude_an_infused_gift
    {H : Type}
    (arisesFromReason exceedsNaturalPower gift : H → Prop)
    (knowledge : H)
    (demonstrativeModel : arisesFromReason knowledge)
    (proposedLimit : ∀ h, arisesFromReason h → ¬ exceedsNaturalPower h)
    (supernatural : ∀ h, gift h → exceedsNaturalPower h) :
    ¬ gift knowledge := fun h => proposedLimit knowledge demonstrativeModel (supernatural knowledge h)

/-- II-II.9.1, arg. 2. The objection compares the distribution of gifts among the saints with Augustine’s observation that many believers lack science. -/
theorem a_believer_without_augustines_science_would_refute_a_universal_gift_if_the_senses_coincided
    {P : Type}
    (saint possessesScience : P → Prop)
    (believer : P)
    (grace : saint believer)
    (limitation : ¬ possessesScience believer) :
    ¬ (∀ p, saint p → possessesScience p) := fun h => limitation (h believer grace)

/-- II-II.9.1, arg. 3. The objection assumes one gift suffices exclusively for each virtue and applies the already established correspondence of understanding to faith. -/
theorem a_uniqueness_assumption_would_leave_no_second_gift_ordered_to_faith
    {G : Type}
    (orderedToFaith : G → Prop)
    (understanding knowledge : G)
    (firstGift : orderedToFaith understanding)
    (different : knowledge ≠ understanding)
    (uniqueness : ∀ g h, orderedToFaith g → orderedToFaith h → g = h) :
    ¬ orderedToFaith knowledge := fun h => different (uniqueness knowledge understanding h firstGift)

/-- II-II.9.1, s. c.. Aquinas cites the enumeration in Isaiah 11 as a source for the gift’s inclusion. -/
theorem isaiahs_list_of_gifts_includes_knowledge
    {G : Type}
    (listedAmongSeven giftOfSpirit : G → Prop)
    (knowledge : G)
    (enumeration : listedAmongSeven knowledge)
    (sourceRule : ∀ g, listedAmongSeven g → giftOfSpirit g) :
    giftOfSpirit knowledge := sourceRule knowledge enumeration

/-- II-II.9.1, ad 1. Aquinas distinguishes certainty as such from the human acquisition of it by reasoning, treating the gift as participation in a divine mode of judgment. -/
theorem a_certain_judgment_need_not_come_through_a_discursive_demonstration
    {A : Type}
    (certain discursive : A → Prop)
    (divineJudgment : A)
    (knowledge : certain divineJudgment)
    (simpleIntuition : ¬ discursive divineJudgment) :
    ¬ (∀ a, certain a → discursive a) := fun h => simpleIntuition (h divineJudgment knowledge)

/-- II-II.9.1, ad 2. The reply distinguishes discernment received by all saints from the particular charism of expounding or defending the faith. -/
theorem knowing_what_to_believe_does_not_entail_ability_to_defend_the_faith_in_public
    {P : Type}
    (discernsCredenda canDefendPublicly : P → Prop)
    (believer : P)
    (commonGift : discernsCredenda believer)
    (noTeachingCharism : ¬ canDefendPublicly believer) :
    ¬ (∀ p, discernsCredenda p → canDefendPublicly p) := fun h => noTeachingCharism (h believer commonGift)

/-- II-II.9.1, ad 3. The reply treats the theological virtue as a common end toward which distinct gifts can each contribute. -/
theorem more_than_one_gift_can_be_ordered_to_the_perfection_of_one_theological_virtue
    {G V : Type}
    (perfects : G → V → Prop)
    (understanding knowledge : G)
    (faith : V)
    (firstOperation : perfects understanding faith)
    (secondOperation : perfects knowledge faith)
    (distinction : understanding ≠ knowledge) :
    ∃ v, ∃ g h, g ≠ h ∧ perfects g v ∧ perfects h v := ⟨faith, understanding, knowledge, distinction, firstOperation, secondOperation⟩

/-- II-II.9.2, arg. 1. The objection joins Augustine on knowledge nourishing faith with the divine object of faith and proposes that objects transfer along this relation. -/
theorem transfer_of_the_proper_object_from_faith_to_what_nourishes_it_would_assign_the_same_object_to_knowledge
    {H : Type}
    (nourishes : H → H → Prop)
    (hasDivineObject : H → Prop)
    (knowledge faith : H)
    (support : nourishes knowledge faith)
    (article : hasDivineObject faith)
    (transfer : ∀ h k, nourishes h k → hasDivineObject k → hasDivineObject h) :
    hasDivineObject knowledge := transfer knowledge faith support article

/-- II-II.9.2, arg. 2. The objection compares acquired metaphysics with the gift through a rule that the worthier knowledge must include divine subjects. -/
theorem ranking_one_discipline_higher_does_not_transfer_metaphysics_subject_without_an_additional_premise
    {H : Type}
    (outranks : H → H → Prop)
    (treatsDivine : H → Prop)
    (gift metaphysics : H)
    (highRank : outranks gift metaphysics)
    (acquiredSubject : treatsDivine metaphysics)
    (proposedTransfer : ∀ h k, outranks h k → treatsDivine k → treatsDivine h) :
    treatsDivine gift := proposedTransfer gift metaphysics highRank acquiredSubject

/-- II-II.9.2, arg. 3. The objection interprets Romans 1 as attributing some knowledge of the invisible through the visible things created. -/
theorem created_effects_can_supply_an_inference_concerning_their_divine_source
    {O : Type}
    (created : O → Prop)
    (discloses : O → O → Prop)
    (effect divineSource : O)
    (creature : created effect)
    (romans : discloses effect divineSource) :
    ∃ x, created x ∧ discloses x divineSource := ⟨effect, creature, romans⟩

/-- II-II.9.2, s. c.. The opposing authority cites Augustine on wisdom for the divine and knowledge for the human within this distinction. -/
theorem augustine_assigns_divine_and_human_matters_distinct_proper_names_of_cognition
    {O : Type}
    (divine human properToWisdom properToKnowledge : O → Prop)
    (ultimate creature : O)
    (twoMatters : divine ultimate ∧ human creature)
    (wisdomName : ∀ x, divine x → properToWisdom x)
    (knowledgeName : ∀ x, human x → properToKnowledge x) :
    properToWisdom ultimate ∧ properToKnowledge creature := ⟨wisdomName ultimate twoMatters.1, knowledgeName creature twoMatters.2⟩

/-- II-II.9.2, ad 1. The reply distinguishes the temporal act of believing within the soul from the eternal thing believed, separating the respects of judgment. -/
theorem an_act_in_the_believer_can_be_temporal_while_having_an_eternal_object
    {A C : Type}
    (temporal : A → Prop)
    (eternal : C → Prop)
    (about : A → C → Prop)
    (act : A)
    (article : C)
    (humanHabit : temporal act)
    (divineContent : eternal article)
    (directedness : about act article) :
    ∃ a c, temporal a ∧ eternal c ∧ about a c := ⟨act, article, humanHabit, divineContent, directedness⟩

/-- II-II.9.2, ad 2. Aquinas grants broad use of the term while defining the particular gift by its created medium of judgment. -/
theorem the_generic_name_of_science_does_not_identify_its_formal_ground
    {H : Type}
    (scienceBroadly judgesThroughCreatures specialGift : H → Prop)
    (judgmentFromHigherCause : H)
    (discipline : scienceBroadly judgmentFromHigherCause)
    (differentMedium : ¬ judgesThroughCreatures judgmentFromHigherCause)
    (restriction : ∀ h, specialGift h → judgesThroughCreatures h) :
    ∃ h, scienceBroadly h ∧ ¬ specialGift h := ⟨judgmentFromHigherCause, discipline, fun h => differentMedium (restriction judgmentFromHigherCause h)⟩

/-- II-II.9.2, ad 3. Aquinas gives a mathematical demonstration about natural matter as an example before applying the distinction of object and medium to judgments about the divine. -/
theorem the_subject_matter_and_the_means_of_demonstration_can_place_one_argument_under_different_descriptions
    {A : Type}
    (aboutNaturalThings proceedsByMathematics mathematicallyClassified : A → Prop)
    (mixedScience : A)
    (subjectMatter : aboutNaturalThings mixedScience)
    (demonstration : proceedsByMathematics mixedScience)
    (formalGround : ∀ a, proceedsByMathematics a → mathematicallyClassified a) :
    ∃ a, aboutNaturalThings a ∧ mathematicallyClassified a := ⟨mixedScience, subjectMatter, formalGround mixedScience demonstration⟩

/-- II-II.9.3, arg. 1. The objection interprets the attribution of action to knowledge in Augustine as defining its entire scope. -/
theorem if_assigning_action_to_knowledge_were_exclusive_the_gift_would_be_wholly_practical
    {H : Type}
    (directsAction onlyPractical : H → Prop)
    (gift : H)
    (augustine : directsAction gift)
    (proposedExclusivity : ∀ h, directsAction h → onlyPractical h) :
    onlyPractical gift := proposedExclusivity gift augustine

/-- II-II.9.3, arg. 2. The objection reads Gregory on piety’s need for discerning knowledge and connects that guidance to practical use. -/
theorem guiding_piety_supplies_a_practical_use_of_knowledge
    {H : Type}
    (directsPiety practicalUse : H → Prop)
    (knowledge : H)
    (gregory : directsPiety knowledge)
    (direction : ∀ h, directsPiety h → practicalUse h) :
    ∃ h, directsPiety h ∧ practicalUse h := ⟨knowledge, gregory, direction knowledge gregory⟩

/-- II-II.9.3, arg. 3. The objection uses James about the one who knows the good and fails to do it, contrasting this with the just recipients of the gift. -/
theorem a_person_can_know_the_good_without_carrying_it_out
    {P : Type}
    (knowsGood performsGood : P → Prop)
    (hearer : P)
    (knowledge : knowsGood hearer)
    (failure : ¬ performsGood hearer) :
    ¬ (∀ p, knowsGood p → performsGood p) := fun h => failure (h hearer knowledge)

/-- II-II.9.3, s. c.. The authority in Gregory supplies the image of overcoming the fasting of ignorance, which Aquinas reads across speculative and practical cognition. -/
theorem a_remedy_for_ignorance_in_both_domains_must_reach_both_domains
    {H : Type}
    (overcomesAllIgnorance reachesSpeculation reachesPractice : H → Prop)
    (knowledge : H)
    (gregorianImage : overcomesAllIgnorance knowledge)
    (theoreticalNeed : ∀ h, overcomesAllIgnorance h → reachesSpeculation h)
    (practicalNeed : ∀ h, overcomesAllIgnorance h → reachesPractice h) :
    reachesSpeculation knowledge ∧ reachesPractice knowledge := ⟨theoreticalNeed knowledge gregorianImage, practicalNeed knowledge gregorianImage⟩

/-- II-II.9.3, ad 1. The reply grants Augustine’s application to action and distinguishes the practical extension from the gift’s principal work. -/
theorem extending_to_action_and_being_exclusively_ordered_to_action_are_different
    {H : Type}
    (extendsToAction hasSpeculativeWork exclusivelyPractical : H → Prop)
    (knowledge : H)
    (extension : extendsToAction knowledge)
    (speculation : hasSpeculativeWork knowledge)
    (exclusion : ∀ h, exclusivelyPractical h → ¬ hasSpeculativeWork h) :
    ∃ h, extendsToAction h ∧ ¬ exclusivelyPractical h := ⟨knowledge, extension, fun h => exclusion knowledge h speculation⟩

/-- II-II.9.3, ad 2. This reply invokes the preceding answer to distinguish the practical use attributed by Gregory from the full scope of knowledge. -/
theorem directing_piety_can_be_a_practical_extension_of_a_gift_that_also_engages_speculation
    {H : Type}
    (extendsToAction hasSpeculativeWork exclusivelyPractical : H → Prop)
    (knowledge : H)
    (extension : extendsToAction knowledge)
    (speculation : hasSpeculativeWork knowledge)
    (exclusion : ∀ h, exclusivelyPractical h → ¬ hasSpeculativeWork h) :
    ∃ h, extendsToAction h ∧ ¬ exclusivelyPractical h := extending_to_action_and_being_exclusively_ordered_to_action_are_different extendsToAction hasSpeculativeWork exclusivelyPractical knowledge extension speculation exclusion

/-- II-II.9.3, ad 3. Aquinas distinguishes speculative knowledge which can be present in an unjust agent from the gift which includes rectitude of judgment. -/
theorem possessing_speculative_information_is_weaker_than_receiving_a_graciously_right_judgment
    {P : Type}
    (hasInformation rightJudgment hasGift : P → Prop)
    (person : P)
    (cognition : hasInformation person)
    (defect : ¬ rightJudgment person)
    (graceRule : ∀ p, hasGift p → rightJudgment p) :
    ∃ p, hasInformation p ∧ ¬ hasGift p := ⟨person, cognition, fun h => defect (graceRule person h)⟩

/-- II-II.9.4, arg. 1. The objection treats goods as principally manifested and as causes of joy, and transfers that priority to the beatitude paired with knowledge. -/
theorem the_priority_of_knowing_goods_would_favor_joy_under_the_objections_correspondence_rule
    {H : Type}
    (primarilyRevealsGoods pairedWithJoy : H → Prop)
    (knowledge : H)
    (goodsFirst : primarilyRevealsGoods knowledge)
    (proposedPairing : ∀ h, primarilyRevealsGoods h → pairedWithJoy h) :
    pairedWithJoy knowledge := proposedPairing knowledge goodsFirst

/-- II-II.9.4, arg. 2. The objection appeals to Wisdom on the joy of contemplation and treats this joy as exhaustive of the affect involved. -/
theorem joy_in_the_work_of_contemplation_would_exclude_sorrow_if_their_objects_were_identical
    {A : Type}
    (joyfulAsConsideration sorrowfulAtSubject : A → Prop)
    (consideration : A)
    (wisdom : joyfulAsConsideration consideration)
    (proposedIncompatibility : ∀ a, joyfulAsConsideration a → ¬ sorrowfulAtSubject a) :
    ¬ sorrowfulAtSubject consideration := proposedIncompatibility consideration wisdom

/-- II-II.9.4, arg. 3. The objection takes the primarily speculative consideration of a creature to have no practical judgment of pursuit or avoidance. -/
theorem restricting_the_correspondence_to_speculation_alone_would_remove_the_motive_for_mourning
    {A : Type}
    (speculativeOnly recommendsAvoidance givesGroundForPracticalMourning : A → Prop)
    (act : A)
    (pureSpeculation : speculativeOnly act)
    (neutral : ∀ a, speculativeOnly a → ¬ recommendsAvoidance a)
    (practicalObject : ∀ a, givesGroundForPracticalMourning a → recommendsAvoidance a) :
    ¬ givesGroundForPracticalMourning act := fun h => neutral act pureSpeculation (practicalObject act h)

/-- II-II.9.4, s. c.. Augustine relates mourning to the discovery that what someone pursued as a good had in fact held them captive. -/
theorem recognizing_a_previously_pursued_apparent_good_as_harmful_can_supply_grounds_for_mourning
    {O : Type}
    (pursuedAsGood recognizedHarm groundsMourning : O → Prop)
    (formerAim : O)
    (priorChoice : pursuedAsGood formerAim)
    (judgment : recognizedHarm formerAim)
    (consequence : ∀ x, pursuedAsGood x → recognizedHarm x → groundsMourning x) :
    groundsMourning formerAim := consequence formerAim priorChoice judgment

/-- II-II.9.4, ad 1. The reply assigns mourning to recognition of a former error and consolation to subsequent right ordering of created goods. -/
theorem judgment_about_created_goods_can_lead_from_grief_over_error_to_consolation_in_their_right_use
    {T : Type}
    (recognizesError grieves rightlyOrdersCreatures consoled : T → Prop)
    (early later : T)
    (pastError : recognizesError early)
    (amendedUse : rightlyOrdersCreatures later)
    (mourning : ∀ t, recognizesError t → grieves t)
    (consolation : ∀ t, rightlyOrdersCreatures t → consoled t) :
    grieves early ∧ consoled later := ⟨mourning early pastError, consolation later amendedUse⟩

/-- II-II.9.4, ad 2. The reply distinguishes delight in the successful act of knowing from grief at its object. -/
theorem joy_in_knowing_a_truth_is_compatible_with_grief_about_the_event_known
    {A O : Type}
    (knows : A → O → Prop)
    (enjoysKnowing : A → Prop)
    (grievesAt : O → Prop)
    (insight : A)
    (wrong : O)
    (knowledge : knows insight wrong)
    (delight : enjoysKnowing insight)
    (grief : grievesAt wrong) :
    ∃ a x, knows a x ∧ enjoysKnowing a ∧ grievesAt x := ⟨insight, wrong, knowledge, delight, grief⟩

/-- II-II.9.4, ad 3. Aquinas distinguishes pure contemplation of creatures from due use and rightly ordered affection in the imperfect beatitude of this life. -/
theorem judgment_about_the_use_of_creatures_bears_on_the_beatitude_of_the_wayfarer
    {A : Type}
    (rightlyUsesCreatures rightlyOrderedAffection servesPresentBeatitude : A → Prop)
    (conduct : A)
    (useOfGoods : rightlyUsesCreatures conduct)
    (affection : rightlyOrderedAffection conduct)
    (endOfWayfarer : ∀ a, rightlyUsesCreatures a → rightlyOrderedAffection a → servesPresentBeatitude a) :
    servesPresentBeatitude conduct := endOfWayfarer conduct useOfGoods affection

end Aquinas.KnowledgeDisputed
