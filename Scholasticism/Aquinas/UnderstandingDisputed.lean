import Scholasticism.Aquinas.EffectsOfFaithDisputed
import Scholasticism.Aquinas.FaithUnderstanding

namespace Aquinas.UnderstandingDisputed

/-- II-II.8.1, arg. 1. The objection takes understanding as the natural grasp of first principles in Aristotle and distinguishes supernatural gifts from what is natural. -/
theorem identifying_every_understanding_with_a_natural_habit_excludes_an_added_gift
    {H : Type}
    (naturalPrinciples addedGift : H → Prop)
    (understanding : H)
    (aristotle : naturalPrinciples understanding)
    (distinction : ∀ h, naturalPrinciples h → ¬ addedGift h) :
    ¬ addedGift understanding := distinction understanding aristotle

/-- II-II.8.1, arg. 2. The objection applies Dionysius on proportionate participation and identifies human cognition with discursive movement. -/
theorem restricting_the_name_of_a_gift_to_the_manner_of_the_recipient_favors_discursive_reason
    {P : Type}
    (knowsDiscursively giftNamedAfterReason : P → Prop)
    (human : P)
    (humanMode : knowsDiscursively human)
    (proposedNaming : ∀ p, knowsDiscursively p → giftNamedAfterReason p) :
    giftNamedAfterReason human := proposedNaming human humanMode

/-- II-II.8.1, arg. 3. The objection compares intellect and will as faculties, then reasons from the absence of a gift named will. -/
theorem a_parity_rule_for_the_names_of_faculties_would_exclude_understanding_as_a_name_of_a_gift
    {F : Type}
    (namesGift : F → Prop)
    (intellect will : F)
    (willName : ¬ namesGift will)
    (symmetryOfNames : namesGift intellect → namesGift will) :
    ¬ namesGift intellect := fun h => willName (symmetryOfNames h)

/-- II-II.8.1, s. c.. Isaiah 11 names the spirit of wisdom and understanding. Aquinas treats the enumeration as a witness to a gift. -/
theorem isaiahs_enumeration_places_understanding_among_the_spirits_gifts
    {G : Type}
    (namedByIsaiah belongsToSpirit : G → Prop)
    (understanding : G)
    (textualAttribution : namedByIsaiah understanding)
    (giftReading : ∀ g, namedByIsaiah g → belongsToSpirit g) :
    ∃ g, namedByIsaiah g ∧ belongsToSpirit g := ⟨understanding, textualAttribution, giftReading understanding textualAttribution⟩

/-- II-II.8.1, ad 1. Aquinas recognizes the natural light of common principles and argues separately from the supernatural end for a further gift. -/
theorem natural_principles_can_be_known_while_a_further_end_calls_for_higher_light
    {C : Type}
    (knownNaturally neededForEnd : C → Prop)
    (principle further : C)
    (naturalInsight : knownNaturally principle)
    (beyond : ¬ knownNaturally further)
    (required : neededForEnd further) :
    (∃ c, knownNaturally c) ∧ ¬ (∀ c, neededForEnd c → knownNaturally c) := ⟨⟨principle, naturalInsight⟩, fun h => beyond (h further required)⟩

/-- II-II.8.1, ad 2. The reply distinguishes the initial grasp of a principle, the reasoning that proceeds from it and the resulting grasp of what was previously unknown. -/
theorem discursive_reasoning_can_begin_and_end_in_acts_of_understanding
    {C : Type}
    (initialGrasp resultingGrasp : C → Prop)
    (reasonFrom : C → C → Prop)
    (premise result : C)
    (first : initialGrasp premise)
    (discourse : reasonFrom premise result)
    (conclusion : ∀ c d, initialGrasp c → reasonFrom c d → resultingGrasp d) :
    ∃ c, initialGrasp c ∧ reasonFrom c result ∧ resultingGrasp result := ⟨premise, first, discourse, conclusion premise result first discourse⟩

/-- II-II.8.1, ad 3. Aquinas gives a linguistic reason: understanding signifies penetration to the interior, whereas willing alone does not specify excellence of desire. -/
theorem two_faculty_names_can_differ_in_whether_they_also_signify_an_excellence
    {F : Type}
    (facultyName signifiesExcellence : F → Prop)
    (understanding will : F)
    (bothNames : facultyName understanding ∧ facultyName will)
    (penetration : signifiesExcellence understanding)
    (simpleAppetite : ¬ signifiesExcellence will) :
    (∃ f, facultyName f ∧ signifiesExcellence f) ∧ ¬ (∀ f, facultyName f → signifiesExcellence f) := ⟨⟨understanding, bothNames.1, penetration⟩, fun h => simpleAppetite (h will bothNames.2)⟩

/-- II-II.8.2, arg. 1. The objection reads understanding through Augustine’s criterion of comprehension and contrasts it with belief short of comprehension. -/
theorem if_understanding_were_always_comprehensive_it_would_exclude_faith_in_that_respect
    {C : Type}
    (understood comprehended believedAsUnseen : C → Prop)
    (perfectGrasp : ∀ c, understood c → comprehended c)
    (limitOfFaith : ∀ c, believedAsUnseen c → ¬ comprehended c) :
    ∀ c, believedAsUnseen c → ¬ understood c := fun c h k => limitOfFaith c h (perfectGrasp c k)

/-- II-II.8.2, arg. 2. The second objection identifies what is understood with what is seen and invokes faith’s reference to the unseen. -/
theorem identifying_intellectual_understanding_with_full_vision_precludes_faith_in_the_same_object
    {C : Type}
    (understood seen believed : C → Prop)
    (visionReading : ∀ c, understood c → seen c)
    (unseen : ∀ c, believed c → ¬ seen c) :
    ∀ c, understood c → ¬ believed c := fun c h k => unseen c k (visionReading c h)

/-- II-II.8.2, arg. 3. The objection reasons a fortiori from science to a more certain understanding, relying on the transfer of incompatibility. -/
theorem an_argument_from_the_exclusion_of_science_needs_an_order_of_incompatible_states
    {C : Type}
    (understands holdsByFaith demonstrativelyKnown : C → Prop)
    (strongerPossession : ∀ c, understands c → demonstrativelyKnown c)
    (exclusion : ∀ c, demonstrativelyKnown c → ¬ holdsByFaith c) :
    ∀ c, understands c → ¬ holdsByFaith c := fun c h => exclusion c (strongerPossession c h)

/-- II-II.8.2, s. c.. Aquinas reads Gregory’s illumination about what is heard with Luke’s account of the disciples’ opened understanding. -/
theorem the_disciples_can_receive_scriptural_understanding_as_believers
    {P : Type}
    (believer understandsScripture : P → Prop)
    (disciple : P)
    (faith : believer disciple)
    (luke : understandsScripture disciple) :
    ¬ (∀ p, believer p → ¬ understandsScripture p) := fun h => h disciple faith luke

/-- II-II.8.2, ad 1. Aquinas’s single reply answers the first three objections by restricting them to complete understanding and distinguishes intelligibility of what is ordered to faith. -/
theorem partial_intelligence_of_the_teaching_and_absence_of_comprehensive_vision_can_coexist
    {C : Type}
    (partiallyUnderstood comprehended believed : C → Prop)
    (claim : C)
    (meaning : partiallyUnderstood claim)
    (lackOfVision : ¬ comprehended claim)
    (faith : believed claim) :
    ∃ c, partiallyUnderstood c ∧ believed c ∧ ¬ comprehended c := ⟨claim, meaning, faith, lackOfVision⟩

/-- II-II.8.3, arg. 1. The objection juxtaposes Gregory’s penetration of higher truths with singular human acts as the objects of practical cognition. -/
theorem excluding_every_singular_action_from_the_lofty_would_restrict_the_gift_to_speculation
    {O : Type}
    (receivedByGift lofty particularAct : O → Prop)
    (higherThings : ∀ x, receivedByGift x → lofty x)
    (opposition : ∀ x, particularAct x → ¬ lofty x) :
    ∀ x, particularAct x → ¬ receivedByGift x := fun x h k => opposition x h (higherThings x k)

/-- II-II.8.3, arg. 2. The objection extends Aristotle’s account of intellectual virtue concerning necessary principles to the higher gift. -/
theorem limiting_the_gift_exclusively_to_necessary_objects_would_exclude_contingent_practical_matters
    {O : Type}
    (objectOfGift necessary practicalContingent : O → Prop)
    (higherRank : ∀ x, objectOfGift x → necessary x)
    (contingency : ∀ x, practicalContingent x → ¬ necessary x) :
    ∀ x, practicalContingent x → ¬ objectOfGift x := fun x h k => contingency x h (higherRank x k)

/-- II-II.8.3, arg. 3. The objection argues that ordinary reason directs practical activity and takes the gift to concern only what exceeds reason. -/
theorem an_exhaustively_natural_account_of_human_actions_would_exclude_a_higher_rule_for_them
    {O : Type}
    (ordinaryAction exceedsNaturalReason subjectOfGift : O → Prop)
    (naturalScope : ∀ x, ordinaryAction x → ¬ exceedsNaturalReason x)
    (supernaturalScope : ∀ x, subjectOfGift x → exceedsNaturalReason x) :
    ∀ x, ordinaryAction x → ¬ subjectOfGift x := fun x h k => naturalScope x h (supernaturalScope x k)

/-- II-II.8.3, s. c.. The cited Psalm supplies Aquinas with an explicit connection between practical action and good understanding. -/
theorem the_psalm_attributes_good_understanding_to_those_who_act
    {P : Type}
    (acts goodUnderstanding : P → Prop)
    (doer : P)
    (deed : acts doer)
    (psalm : ∀ p, acts p → goodUnderstanding p) :
    ∃ p, acts p ∧ goodUnderstanding p := ⟨doer, deed, psalm doer deed⟩

/-- II-II.8.3, ad 1. Aquinas places the height of a practical subject in its relation to a higher rule and end. -/
theorem a_singular_action_can_be_considered_in_relation_to_eternal_law_and_beatitude
    {A : Type}
    (singular referredToEternalLaw nobleByRelation : A → Prop)
    (deed : A)
    (particular : singular deed)
    (higherRule : referredToEternalLaw deed)
    (order : ∀ a, referredToEternalLaw a → nobleByRelation a) :
    ∃ a, singular a ∧ nobleByRelation a := ⟨deed, particular, order deed higherRule⟩

/-- II-II.8.3, ad 2. The reply distinguishes considering eternal truths in themselves from considering them as rules governing human actions. -/
theorem a_necessary_principle_can_be_considered_as_the_rule_of_a_contingent_act
    {R A : Type}
    (necessary : R → Prop)
    (contingent : A → Prop)
    (regulates : R → A → Prop)
    (ruleOfAction : R)
    (deed : A)
    (necessity : necessary ruleOfAction)
    (practical : contingent deed)
    (governing : regulates ruleOfAction deed) :
    ∃ r a, necessary r ∧ contingent a ∧ regulates r a := ⟨ruleOfAction, deed, necessity, practical, governing⟩

/-- II-II.8.3, ad 3. The reply distinguishes practical reasoning about an act from the higher consideration of the same act under eternal law. -/
theorem one_deed_can_be_measured_by_natural_reason_and_by_a_rule_exceeding_it
    {R A : Type}
    (receivedNaturally : R → Prop)
    (regulates : R → A → Prop)
    (naturalRule eternalLaw : R)
    (deed : A)
    (natural : receivedNaturally naturalRule ∧ regulates naturalRule deed)
    (higher : ¬ receivedNaturally eternalLaw ∧ regulates eternalLaw deed) :
    (∃ r, receivedNaturally r ∧ regulates r deed) ∧ ∃ r, ¬ receivedNaturally r ∧ regulates r deed := ⟨⟨naturalRule, natural⟩, eternalLaw, higher⟩

/-- II-II.8.4, arg. 1. The objection invokes Gregory on dullness of mind and gives some graced person still slow to understand. -/
theorem treating_the_gift_as_excluding_every_instance_of_dullness_yields_an_objection_from_graced_believers
    {P : Type}
    (inGrace dull hasGift : P → Prop)
    (person : P)
    (grace : inGrace person)
    (limitation : dull person)
    (universalOpposition : ∀ p, hasGift p → ¬ dull p) :
    ¬ (∀ p, inGrace p → hasGift p) := fun h => universalOpposition person (h person grace) limitation

/-- II-II.8.4, arg. 2. The objection takes Augustine’s exhortation to prayer as indicating an absence of the gift in a believer who prays. -/
theorem prayer_for_understanding_can_be_read_as_a_witness_against_every_believer_already_having_it
    {P : Type}
    (believes praysForUnderstanding lacksGift : P → Prop)
    (supplicant : P)
    (faith : believes supplicant)
    (prayer : praysForUnderstanding supplicant)
    (interpretation : ∀ p, praysForUnderstanding p → lacksGift p) :
    ∃ p, believes p ∧ lacksGift p := ⟨supplicant, faith, interpretation supplicant prayer⟩

/-- II-II.8.4, arg. 3. The objection cites Gregory on loss of penetration after pride and assumes that absence in an episode entails withdrawal of the gift. -/
theorem an_apparent_withdrawal_from_a_graced_person_challenges_an_unqualified_persistence_claim
    {T : Type}
    (graceHeld penetrationMissing giftPresent : T → Prop)
    (episode : T)
    (grace : graceHeld episode)
    (dullness : penetrationMissing episode)
    (withdrawal : ∀ t, penetrationMissing t → ¬ giftPresent t) :
    ¬ (∀ t, graceHeld t → giftPresent t) := fun h => withdrawal episode dullness (h episode grace)

/-- II-II.8.4, s. c.. Aquinas combines the Psalm concerning lack of understanding with John 8 on following Christ outside darkness. -/
theorem the_psalm_and_johns_darkness_imagery_support_a_condition_on_those_in_grace
    {P : Type}
    (inGrace lacksUnderstanding walksInDarkness : P → Prop)
    (psalm : ∀ p, lacksUnderstanding p → walksInDarkness p)
    (john : ∀ p, inGrace p → ¬ walksInDarkness p) :
    ∀ p, inGrace p → ¬ lacksUnderstanding p := fun p h k => john p h (psalm p k)

/-- II-II.8.4, ad 1. The reply restricts what is sufficiently supplied by the Spirit to matters necessary for salvation. -/
theorem adequate_understanding_of_what_is_necessary_can_coexist_with_dullness_elsewhere
    {C : Type}
    (necessary understood : C → Prop)
    (ancillary : C)
    (sufficiency : ∀ c, necessary c → understood c)
    (limitation : ¬ understood ancillary) :
    (∀ c, necessary c → understood c) ∧ ¬ necessary ancillary := ⟨sufficiency, fun h => limitation (sufficiency ancillary h)⟩

/-- II-II.8.4, ad 2. The reply identifies the understanding required in every believer as a practical recognition that the teaching should be held. -/
theorem knowing_that_an_article_is_to_be_believed_is_weaker_than_comprehending_it_fully
    {C : Type}
    (recognizesAsCredible comprehends : C → Prop)
    (article : C)
    (recognition : recognizesAsCredible article)
    (excess : ¬ comprehends article) :
    ¬ (∀ c, recognizesAsCredible c → comprehends c) := fun h => excess (h article recognition)

/-- II-II.8.4, ad 3. Aquinas allows loss of clarity in other matters while maintaining what is needed for salvation. -/
theorem the_loss_of_clarity_about_a_secondary_matter_does_not_remove_all_necessary_instruction
    {C : Type}
    (required clear : C → Prop)
    (secondary : C)
    (preserved : ∀ c, required c → clear c)
    (withdrawal : ¬ clear secondary) :
    ¬ required secondary ∧ ¬ (∀ c, clear c) := ⟨fun h => withdrawal (preserved secondary h), fun h => withdrawal (h secondary)⟩

end Aquinas.UnderstandingDisputed
