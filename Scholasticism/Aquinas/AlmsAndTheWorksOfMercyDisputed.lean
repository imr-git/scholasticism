import Scholasticism.Aquinas.BeneficenceAndItsCircumstancesDisputed
import Scholasticism.Aquinas.CharityAndAlms

namespace Aquinas.AlmsAndTheWorksOfMercyDisputed

/-- II-II.32.1, arg. 1. First Corinthians 13 supplies the objection’s case of distributing all one possesses to the poor without having charity. -/
theorem pauls_distribution_of_all_ones_goods_is_a_possible_outward_act_without_charity
    {P : Type}
    (distributesToPoor hasCharity : P → Prop)
    (giver : P)
    (outward : distributesToPoor giver)
    (paul : ¬ hasCharity giver) :
    ¬ (∀ p, distributesToPoor p → hasCharity p) := fun h => paul (h giver outward)

/-- II-II.32.1, arg. 2. The objection reads Daniel 4 about alms for sins through its account of satisfaction as an act of justice. This establishes the positive attribution before any claim of exclusivity. -/
theorem daniels_treatment_of_alms_as_satisfaction_supports_an_attribution_to_justice
    {A : Type}
    (satisfactory orderedToJustice : A → Prop)
    (gift : A)
    (daniel : satisfactory gift)
    (satisfaction : ∀ a, satisfactory a → orderedToJustice a) :
    orderedToJustice gift := satisfaction gift daniel

/-- II-II.32.1, arg. 3. The objector reads Hebrews 13 on sacrifices of beneficence and sharing as making the act one of divine worship. -/
theorem hebrews_description_of_sharing_as_sacrifice_assigns_an_aspect_of_the_act_to_worship
    {A : Type}
    (offeredAsSacrifice pertainsToWorship : A → Prop)
    (gift : A)
    (hebrews : offeredAsSacrifice gift)
    (worship : ∀ a, offeredAsSacrifice a → pertainsToWorship a) :
    pertainsToWorship gift := worship gift hebrews

/-- II-II.32.1, arg. 4. The objection cites Ethics IV and characterizes alms as a gift made for a good end. It still needs a premise about exclusivity to infer an exclusion of charity. -/
theorem giving_for_the_good_meets_the_aristotelian_condition_for_liberality_proposed_in_the_objection
    {A : Type}
    (givesForGood actOfLiberality : A → Prop)
    (alms : A)
    (gift : givesForGood alms)
    (reading : ∀ a, givesForGood a → actOfLiberality a) :
    actOfLiberality alms := reading alms gift

/-- II-II.32.1, s. c.. Aquinas cites First John 3 about closing oneself to a brother in manifest need while possessing the means to help. -/
theorem first_johns_case_of_available_goods_and_an_unhelped_brother_tests_the_claim_of_charity
    {P : Type}
    (hasGoods seesNeed closesHeart hasCharity : P → Prop)
    (observer : P)
    (circumstances : hasGoods observer ∧ seesNeed observer)
    (refusal : closesHeart observer)
    (john : ∀ p, hasCharity p → hasGoods p → seesNeed p → ¬ closesHeart p) :
    ¬ hasCharity observer := fun h => john observer h circumstances.1 circumstances.2 refusal

/-- II-II.32.1, ad 1. Aquinas compares a just deed performed from fear or hope with the act done from a just habit. The same distinction interprets Paul’s example of outward distribution. -/
theorem the_material_act_of_giving_can_lack_the_motive_required_of_the_formal_act_of_charity
    {A : Type}
    (outwardGift formalAlms rightMotive : A → Prop)
    (gift : A)
    (work : outwardGift gift)
    (motiveMissing : ¬ rightMotive gift)
    (form : ∀ a, formalAlms a → rightMotive a) :
    ∃ a, outwardGift a ∧ ¬ formalAlms a := ⟨gift, work, fun h => motiveMissing (form gift h)⟩

/-- II-II.32.1, ad 2. The reply distinguishes eliciting an act from directing it to a further end. A single alms can spring from mercy and be ordered to satisfaction under justice. -/
theorem an_act_elicited_by_mercy_can_be_directed_to_satisfaction_by_another_virtue
    {A H E : Type}
    (elicitedBy commandedBy : A → H → Prop)
    (directedTo : A → E → Prop)
    (commandsEnd : H → E → Prop)
    (alms : A)
    (mercy justice : H)
    (satisfaction : E)
    (relief : elicitedBy alms mercy)
    (endOfAct : directedTo alms satisfaction)
    (authority : commandsEnd justice satisfaction)
    (direction : ∀ a v e, directedTo a e → commandsEnd v e → commandedBy a v) :
    elicitedBy alms mercy ∧ commandedBy alms justice := ⟨relief, direction alms justice satisfaction endOfAct authority⟩

/-- II-II.32.1, ad 3. The collective reference back applies the distinction between elicitation and direction to Hebrews and the virtue of worship. -/
theorem the_same_act_can_be_offered_to_god_and_immediately_motivated_by_relief_of_need
    {A : Type}
    (offeredToGod directlyRelievesNeed actOfWorship : A → Prop)
    (alms : A)
    (offering : offeredToGod alms)
    (relief : directlyRelievesNeed alms)
    (endOfOffering : ∀ a, offeredToGod a → actOfWorship a) :
    actOfWorship alms ∧ directlyRelievesNeed alms := ⟨endOfOffering alms offering, relief⟩

/-- II-II.32.1, ad 4. The reply describes attachment to wealth as a possible impediment. Liberality bears on one’s retention of resources, while the poor person’s need supplies another relation. -/
theorem liberality_can_remove_an_obstacle_to_giving_without_supplying_the_need_that_moves_mercy
    {P A : Type}
    (liberal excessivelyAttached : P → Prop)
    (relievesNeed : A → Prop)
    (giver : P)
    (gift : A)
    (virtue : liberal giver)
    (moderation : ∀ p, liberal p → ¬ excessivelyAttached p)
    (relief : relievesNeed gift) :
    ¬ excessivelyAttached giver ∧ relievesNeed gift := ⟨moderation giver virtue, relief⟩

/-- II-II.32.2, arg. 1. The objector appeals to Matthew 10 and to the absence of burial from Matthew 25. The proof records the disputed test requiring sensible benefit. -/
theorem the_objection_to_burial_assumes_that_bodily_assistance_requires_a_present_sensation_in_the_recipient
    {W : Type}
    (sensibleBenefit countsAsAlms : W → Prop)
    (burial : W)
    (death : ¬ sensibleBenefit burial)
    (restriction : ∀ w, countsAsAlms w → sensibleBenefit w) :
    ¬ countsAsAlms burial := fun h => death (restriction burial h)

/-- II-II.32.2, arg. 2. The objector gives guidance of the blind and support of the lame as purportedly unlisted cases. The proof makes the missing-remedy condition explicit for the reply to examine. -/
theorem a_human_need_without_any_listed_remedy_would_refute_the_claim_that_the_list_covers_the_needs
    {N W : Type}
    (need : N → Prop)
    (listed : W → Prop)
    (relieves : W → N → Prop)
    (impairment : N)
    (humanNeed : need impairment)
    (allegedlyAbsent : ∀ w, listed w → ¬ relieves w impairment) :
    ¬ (∀ n, need n → ∃ w, listed w ∧ relieves w n) := fun universal => by
  obtain ⟨w, hw, relief⟩ := universal impairment humanNeed
  exact allegedlyAbsent w hw relief

/-- II-II.32.2, arg. 3. The objection infers from correction’s appearance of severity to its exclusion from the works of mercy. -/
theorem correction_would_be_excluded_from_alms_if_the_severity_of_its_execution_excluded_a_merciful_motive
    {W : Type}
    (severe merciful countsAsAlms : W → Prop)
    (correction : W)
    (execution : severe correction)
    (exclusion : ∀ w, severe w → ¬ merciful w)
    (definitionOfAlms : ∀ w, countsAsAlms w → merciful w) :
    ¬ countsAsAlms correction := fun h => exclusion correction execution (definitionOfAlms correction h)

/-- II-II.32.2, arg. 4. The objector supposes a duty to teach whenever the donor knows what another does not, without regard yet for what the learner needs. -/
theorem treating_every_gap_in_knowledge_as_an_obligation_to_teach_produces_the_objectors_unbounded_requirement
    {P K : Type}
    (knows : P → K → Prop)
    (mustTeach : P → P → K → Prop)
    (teacher learner : P)
    (topic : K)
    (asymmetry : knows teacher topic ∧ ¬ knows learner topic)
    (unrestricted : ∀ t l x, knows t x → ¬ knows l x → mustTeach t l x) :
    mustTeach teacher learner topic := unrestricted teacher learner topic asymmetry.1 asymmetry.2

/-- II-II.32.2, s. c.. Gregory enumerates abilities that can serve a neighbor, including a person’s chance to speak to the wealthy for the poor. This proof isolates that case. -/
theorem gregorys_case_of_advocacy_for_the_poor_extends_help_beyond_the_transfer_of_money
    {P : Type}
    (hasAccess canIntercede obligatedToSpeak wealthy : P → Prop)
    (advocate : P)
    (access : hasAccess advocate)
    (ability : ∀ p, hasAccess p → canIntercede p)
    (stewardship : ∀ p, canIntercede p → obligatedToSpeak p)
    (distinction : ¬ wealthy advocate) :
    ∃ p, obligatedToSpeak p ∧ ¬ wealthy p := ⟨advocate, stewardship advocate (ability advocate access), distinction⟩

/-- II-II.32.2, ad 1. Aquinas considers the person’s memory and earlier concern for their body, and adduces Tobias and those who buried Christ. The proof isolates the reason of honor. -/
theorem burial_can_preserve_remembrance_or_honor_without_giving_the_dead_a_present_sensation
    {A : Type}
    (preservesHonor sensibleRelief charitableWork : A → Prop)
    (burial : A)
    (memory : preservesHonor burial)
    (limitation : ¬ sensibleRelief burial)
    (respect : ∀ a, preservesHonor a → charitableWork a) :
    ∃ a, charitableWork a ∧ ¬ sensibleRelief a := ⟨burial, respect burial memory, limitation⟩

inductive WorkOfMercy where
  | feed
  | giveDrink
  | clothe
  | offerShelter
  | visitSick
  | redeemCaptives
  | buryDead
  | teach
  | counsel
  | console
  | correct
  | forgive
  | bearBurdens
  | pray
  deriving DecidableEq

inductive CaseOfNeed where
  | hunger
  | thirst
  | lackOfClothing
  | lackOfShelter
  | sickness
  | captivity
  | unburiedDead
  | ignorance
  | uncertainty
  | sorrow
  | fault
  | offenseReceived
  | burden
  | needOfDivineAid
  | blindness
  | lameness
  | oppression
  deriving DecidableEq

def fittingWork : CaseOfNeed → WorkOfMercy
  | .hunger => .feed
  | .thirst => .giveDrink
  | .lackOfClothing => .clothe
  | .lackOfShelter => .offerShelter
  | .sickness => .visitSick
  | .captivity => .redeemCaptives
  | .unburiedDead => .buryDead
  | .ignorance => .teach
  | .uncertainty => .counsel
  | .sorrow => .console
  | .fault => .correct
  | .offenseReceived => .forgive
  | .burden => .bearBurdens
  | .needOfDivineAid => .pray
  | .blindness => .visitSick
  | .lameness => .visitSick
  | .oppression => .redeemCaptives

def representativeNeed : WorkOfMercy → CaseOfNeed
  | .feed => .hunger
  | .giveDrink => .thirst
  | .clothe => .lackOfClothing
  | .offerShelter => .lackOfShelter
  | .visitSick => .sickness
  | .redeemCaptives => .captivity
  | .buryDead => .unburiedDead
  | .teach => .ignorance
  | .counsel => .uncertainty
  | .console => .sorrow
  | .correct => .fault
  | .forgive => .offenseReceived
  | .bearBurdens => .burden
  | .pray => .needOfDivineAid


/-- II-II.32.2, ad 2. Aquinas subsumes blindness and lameness under infirmity and external oppression under captivity. A finite classification includes all fourteen named works in the article and the three additional cases he discusses. -/
theorem additional_examples_of_need_fall_under_listed_works_without_exhausting_their_instances :
    (∀ w, fittingWork (representativeNeed w) = w) ∧
      fittingWork .blindness = fittingWork .sickness ∧
      fittingWork .lameness = fittingWork .sickness ∧
      fittingWork .oppression = fittingWork .captivity := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro w
  cases w <;> rfl

/-- II-II.32.2, ad 3. Aquinas reads Proverbs 27 through the good willed by the person correcting the friend, distinguishing this intention from the outward manner. -/
theorem a_correction_can_be_severe_in_execution_and_merciful_in_its_purpose
    {A : Type}
    (severe intendsRecovery mercifulInPurpose : A → Prop)
    (correction : A)
    (manner : severe correction)
    (intention : intendsRecovery correction)
    (motive : ∀ a, intendsRecovery a → mercifulInPurpose a) :
    ∃ a, severe a ∧ mercifulInPurpose a := ⟨correction, manner, motive correction intention⟩

/-- II-II.32.2, ad 4. Aquinas restricts educational alms to a relevant deficiency and specifies person, place and time as circumstances of its exercise. -/
theorem the_need_for_teaching_depends_on_what_the_person_ought_to_know_and_the_fitness_of_the_occasion
    {P K : Type}
    (ignorant oughtToKnow fittingOccasion shouldTeach : P → K → Prop)
    (learner : P)
    (topic : K)
    (gap : ignorant learner topic)
    (relevant : oughtToKnow learner topic)
    (timing : fittingOccasion learner topic)
    (instruction : ∀ p k, ignorant p k → oughtToKnow p k → fittingOccasion p k → shouldTeach p k) :
    shouldTeach learner topic := instruction learner topic gap relevant timing

/-- II-II.32.3, arg. 1. The objector considers the body more needy and applies a rule making degree of need the decisive measure of praise. -/
theorem judging_the_two_works_by_need_alone_gives_the_objectors_priority_for_bodily_relief
    {W : Type}
    (greaterNeed higherPraise : W → W → Prop)
    (bodily spiritual : W)
    (comparison : greaterNeed bodily spiritual)
    (measure : ∀ a b, greaterNeed a b → higherPraise a b) :
    higherPraise bodily spiritual := measure bodily spiritual comparison

/-- II-II.32.3, arg. 2. The objector cites Luke 14 on returned invitations and extends it to unintended gains from prayer and teaching. -/
theorem the_objection_from_recompense_counts_the_teachers_own_gain_as_if_every_such_gain_diminished_merit
    {W : Type}
    (benefitsGiver diminishedMerit : W → Prop)
    (teaching prayer : W)
    (gains : benefitsGiver teaching ∧ benefitsGiver prayer)
    (extension : ∀ w, benefitsGiver w → diminishedMerit w) :
    diminishedMerit teaching ∧ diminishedMerit prayer := ⟨extension teaching gains.1, extension prayer gains.2⟩

/-- II-II.32.3, arg. 3. The objector cites Job and Philemon on the comfort of the person helped and takes greater present satisfaction as the measure of the act. -/
theorem a_recipients_greater_delight_in_material_help_yields_priority_only_under_a_recipient_satisfaction_test
    {W : Type}
    (pleasesMore higher : W → W → Prop)
    (bodily spiritual : W)
    (caseOfNeed : pleasesMore bodily spiritual)
    (satisfaction : ∀ a b, pleasesMore a b → higher a b) :
    higher bodily spiritual := satisfaction bodily spiritual caseOfNeed

/-- II-II.32.3, s. c.. Augustine’s reading of the Sermon on the Mount commends explaining the just refusal as a good to the person asking. The proof exhibits help together with refusal of the requested item. -/
theorem augustines_refusal_of_an_unjust_request_can_still_supply_a_better_gift_through_instruction
    {A : Type}
    (refusesRequest explainsJustice helps : A → Prop)
    (response : A)
    (refusal : refusesRequest response)
    (instruction : explainsJustice response)
    (benefit : ∀ a, explainsJustice a → helps a) :
    ∃ a, refusesRequest a ∧ helps a := ⟨response, refusal, benefit response instruction⟩

/-- II-II.32.3, ad 1. The reply grants priority to the greater need when other things are equal and identifies the kind of good needed as a further consideration. -/
theorem a_comparison_ceteris_paribus_by_need_cannot_settle_cases_in_which_the_kind_of_good_also_differs
    {W : Type}
    (greaterNeed sameOtherFactors priority : W → W → Prop)
    (bodily spiritual : W)
    (need : greaterNeed bodily spiritual)
    (rule : ∀ a b, greaterNeed a b → sameOtherFactors a b → priority a b)
    (inverseCase : ¬ priority bodily spiritual) :
    ¬ sameOtherFactors bodily spiritual := fun same => inverseCase (rule bodily spiritual need same)

/-- II-II.32.3, ad 2. Aquinas treats an unintended return as analogous to the fame that followed Cato in Sallust. He also distinguishes the intent to receive spiritual and material goods. -/
theorem an_unintended_return_can_accompany_a_gift_without_the_loss_of_merit_due_to_a_sought_reward
    {A : Type}
    (bringsReturn intendsReturn reducedByReturn : A → Prop)
    (teaching : A)
    (gain : bringsReturn teaching)
    (motive : ¬ intendsReturn teaching)
    (test : ∀ a, reducedByReturn a → intendsReturn a) :
    bringsReturn teaching ∧ ¬ reducedByReturn teaching := ⟨gain, fun h => motive (test teaching h)⟩

/-- II-II.32.3, ad 3. The reply locates the measure in what the recipient ought reasonably to will and distinguishes this from what a disordered will presently prefers. -/
theorem the_recipient_can_prefer_a_gift_that_a_rightly_ordered_will_would_rank_lower
    {W : Type}
    (desiredBefore reasonableBefore : W → W → Prop)
    (a b : W)
    (desire : desiredBefore a b)
    (reason : reasonableBefore b a)
    (direction : ∀ x y, reasonableBefore x y → ¬ reasonableBefore y x) :
    ¬ (∀ x y, desiredBefore x y → reasonableBefore x y) := fun h => direction b a reason (h a b desire)

end Aquinas.AlmsAndTheWorksOfMercyDisputed
