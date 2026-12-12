import Scholasticism.Aquinas.UnityAndCertaintyDisputed
import Scholasticism.Aquinas.FaithInItsSubjects

namespace Aquinas.SubjectsOfFaithDisputed

/-- II-II.5.1, arg. 1. The objection reads the original state through a strong understanding of contemplation and applies the exclusion of faith by vision. -/
theorem identifying_original_contemplation_with_vision_of_the_divine_essence_would_exclude_faith
    {P : Type}
    (originallyContemplates seesEssence needsFaith : P → Prop)
    (firstHuman : P)
    (originalState : originallyContemplates firstHuman)
    (readingOfVision : ∀ p, originallyContemplates p → seesEssence p)
    (fulfillment : ∀ p, seesEssence p → ¬ needsFaith p) :
    ¬ needsFaith firstHuman := fulfillment firstHuman (readingOfVision firstHuman originalState)

/-- II-II.5.1, arg. 2. The objection treats darkness as a penalty for sin and faith as the obscure cognition of First Corinthians 13. -/
theorem equating_all_obscurity_with_penal_darkness_would_exclude_faith_in_innocence
    {P : Type}
    (penalDarkness obscureKnowledge faith : P → Prop)
    (innocent : P)
    (noPenalty : ¬ penalDarkness innocent)
    (allObscurityPenalty : ∀ p, obscureKnowledge p → penalDarkness p)
    (mirror : ∀ p, faith p → obscureKnowledge p) :
    ¬ faith innocent := fun h => noPenalty (allObscurityPenalty innocent (mirror innocent h))

/-- II-II.5.1, arg. 3. The objection construes hearing in Romans 10 as instruction by another outward speaker. -/
theorem taking_pauls_hearing_as_exclusively_exterior_would_require_an_exterior_speaker_in_the_first_state
    {P : Type}
    (receivesExternalSpeech hasFaith : P → Prop)
    (firstCreature : P)
    (noExternalPreacher : ¬ receivesExternalSpeech firstCreature)
    (readingOfHearing : ∀ p, hasFaith p → receivesExternalSpeech p) :
    ¬ hasFaith firstCreature := fun h => noExternalPreacher (readingOfHearing firstCreature h)

/-- II-II.5.1, s. c.. Aquinas applies the condition in Hebrews 11 to human and angel before final attainment. -/
theorem the_first_human_and_angel_share_the_condition_of_approaching_god
    {P : Type}
    (approachingGod needsFaith : P → Prop)
    (human angel : P)
    (firstState : approachingGod human ∧ approachingGod angel)
    (hebrews : ∀ p, approachingGod p → needsFaith p) :
    needsFaith human ∧ needsFaith angel := ⟨hebrews human firstState.1, hebrews angel firstState.2⟩

/-- II-II.5.1, ad 1. Aquinas grants a higher contemplation before sin than the ordinary human state while denying that it was the vision of the blessed. -/
theorem superior_prebeatific_contemplation_need_not_be_vision_by_essence
    {P : Type}
    (elevatedContemplation seesEssence hasBeatificVision : P → Prop)
    (firstHuman : P)
    (higherKnowledge : elevatedContemplation firstHuman)
    (stillOnWay : ¬ seesEssence firstHuman)
    (beatificObject : ∀ p, hasBeatificVision p → seesEssence p) :
    ∃ p, elevatedContemplation p ∧ ¬ hasBeatificVision p := ⟨firstHuman, higherKnowledge, fun h => stillOnWay (beatificObject firstHuman h)⟩

/-- II-II.5.1, ad 2. Aquinas assigns the creature a natural limitation in comparison with divine light even when guilt and punishment are absent. -/
theorem a_creatures_natural_limit_is_distinct_from_obscurity_due_to_punishment
    {P : Type}
    (finiteUnderstanding suffersPenalty limitedBeforeDivineLight : P → Prop)
    (innocent : P)
    (createdMind : finiteUnderstanding innocent)
    (blameless : ¬ suffersPenalty innocent)
    (disproportion : ∀ p, finiteUnderstanding p → limitedBeforeDivineLight p) :
    ∃ p, limitedBeforeDivineLight p ∧ ¬ suffersPenalty p := ⟨innocent, disproportion innocent createdMind, blameless⟩

/-- II-II.5.1, ad 3. The reply appeals to the Psalmist hearing what the Lord speaks within and distinguishes outward instruction from inspiration. -/
theorem inward_divine_instruction_supplies_a_distinct_sense_of_hearing
    {P : Type}
    (inwardlyInspired receivesTeaching externalPreacher : P → Prop)
    (firstCreature : P)
    (interiorWord : inwardlyInspired firstCreature)
    (instruction : ∀ p, inwardlyInspired p → receivesTeaching p)
    (noHumanSpeaker : ¬ externalPreacher firstCreature) :
    ∃ p, receivesTeaching p ∧ ¬ externalPreacher p := ⟨firstCreature, instruction firstCreature interiorWord, noHumanSpeaker⟩

/-- II-II.5.2, arg. 1. The objection joins Augustine’s statement about the will with the premise that the demons lack a good deliberate will. -/
theorem making_every_assent_a_good_deliberate_choice_would_exclude_belief_in_the_demons
    {P : Type}
    (assentsToDivineTruth goodDeliberateWill : P → Prop)
    (demon : P)
    (absence : ¬ goodDeliberateWill demon)
    (volitionalReading : ∀ p, assentsToDivineTruth p → goodDeliberateWill p) :
    ¬ assentsToDivineTruth demon := fun h => absence (volitionalReading demon h)

/-- II-II.5.2, arg. 2. The objection reads the gift of Ephesians 2 as exhaustive of every kind of belief and assumes the fall deprived the demons of those gifts. -/
theorem identifying_every_belief_with_a_gratuitous_gift_would_exclude_belief_after_the_loss_of_grace
    {P : Type}
    (hasBelief retainsGratuitousGift : P → Prop)
    (demon : P)
    (fall : ¬ retainsGratuitousGift demon)
    (divineGift : ∀ p, hasBelief p → retainsGratuitousGift p) :
    ¬ hasBelief demon := fun h => fall (divineGift demon h)

/-- II-II.5.2, arg. 3. The objection assumes that a human unbeliever would be worse than a believing demon and rejects that ordering. -/
theorem ranking_malice_by_absence_of_belief_alone_would_create_the_comparison_the_objection_rejects
    {P : Type}
    (believes : P → Prop)
    (moreMalicious : P → P → Prop)
    (unbeliever demon : P)
    (humanState : ¬ believes unbeliever)
    (proposedMeasure : ∀ p q, ¬ believes p → believes q → moreMalicious p q)
    (rejectedRank : ¬ moreMalicious unbeliever demon) :
    ¬ believes demon := fun h => rejectedRank (proposedMeasure unbeliever demon humanState h)

/-- II-II.5.2, s. c.. James 2 supplies a biblical counterexample to the supposed incompatibility of believing and trembling in a demon. -/
theorem james_assigns_belief_and_trembling_to_the_same_subject
    {P : Type}
    (demon believes trembles : P → Prop)
    (subjectOfText : P)
    (referent : demon subjectOfText)
    (james : believes subjectOfText ∧ trembles subjectOfText) :
    ∃ p, demon p ∧ believes p ∧ trembles p := ⟨subjectOfText, referent, james⟩

/-- II-II.5.2, ad 1. Aquinas distinguishes being compelled by the evident signs from freely embracing the truth for love of the good. -/
theorem assent_impelled_by_signs_does_not_itself_merit_praise_for_the_will
    {P : Type}
    (compelledBySigns assents freelyCommended : P → Prop)
    (demon : P)
    (signs : compelledBySigns demon)
    (evidence : ∀ p, compelledBySigns p → assents p)
    (praiseOfWill : ∀ p, freelyCommended p → ¬ compelledBySigns p) :
    ∃ p, assents p ∧ ¬ freelyCommended p := ⟨demon, evidence demon signs, fun h => praiseOfWill demon h signs⟩

/-- II-II.5.2, ad 2. Aquinas contrasts the demons’ natural acuity with the affection for the good that belongs to the gratuitous gift, even when faith is unformed. -/
theorem a_natural_intellect_recognizing_signs_can_be_distinguished_from_a_gracious_inclination_to_the_good
    {P : Type}
    (recognizesSigns inclinedToGood gratuitousFaith : P → Prop)
    (demon : P)
    (acuity : recognizesSigns demon)
    (illWill : ¬ inclinedToGood demon)
    (characteristic : ∀ p, gratuitousFaith p → inclinedToGood p) :
    ∃ p, recognizesSigns p ∧ ¬ gratuitousFaith p := ⟨demon, acuity, fun h => illWill (characteristic demon h)⟩

/-- II-II.5.2, ad 3. Aquinas says the demons resent the force of the signs, so their assent supplies no ground for inferring less malice of will. -/
theorem forced_recognition_and_a_will_opposed_to_what_is_recognized_can_coexist
    {P : Type}
    (assents resentsEvidence goodDisposition : P → Prop)
    (demon : P)
    (signs : assents demon)
    (opposition : resentsEvidence demon)
    (goodWill : ∀ p, goodDisposition p → ¬ resentsEvidence p) :
    ¬ (∀ p, assents p → goodDisposition p) := fun h => goodWill demon (h demon signs) opposition

/-- II-II.5.3, arg. 1. The objection treats every assent to an article as requiring the same supernatural assistance in a faithful or dissenting subject. -/
theorem an_equal_need_for_assistance_would_follow_if_the_two_people_assented_by_the_same_kind_of_act
    {P : Type}
    (assentsToArticle needsGift : P → Prop)
    (catholic dissenter : P)
    (firstAssent : assentsToArticle catholic)
    (secondAssent : assentsToArticle dissenter)
    (uniformMode : ∀ p, assentsToArticle p → needsGift p) :
    needsGift catholic ∧ needsGift dissenter := ⟨uniformMode catholic firstAssent, uniformMode dissenter secondAssent⟩

/-- II-II.5.3, arg. 2. The objection uses selective knowledge within geometry as an analogy to holding some articles of faith. -/
theorem one_geometer_can_possess_one_conclusion_without_knowing_another
    {C : Type}
    (geometrical known : C → Prop)
    (first second : C)
    (firstTheorem : geometrical first ∧ known first)
    (furtherTheorem : geometrical second ∧ ¬ known second) :
    (∃ c, geometrical c ∧ known c) ∧ ¬ (∀ c, geometrical c → known c) := ⟨⟨first, firstTheorem⟩, fun h => furtherTheorem.2 (h second furtherTheorem.1)⟩

/-- II-II.5.3, arg. 3. The objection supplies partial obedience in conduct as an analogy for partial belief. -/
theorem compliance_with_one_precept_does_not_show_compliance_with_all_precepts
    {C : Type}
    (aPrecept performed : C → Prop)
    (one another : C)
    (obeyed : aPrecept one ∧ performed one)
    (disobeyed : aPrecept another ∧ ¬ performed another) :
    (∃ c, aPrecept c ∧ performed c) ∧ ¬ (∀ c, aPrecept c → performed c) := ⟨⟨one, obeyed⟩, fun h => disobeyed.2 (h another disobeyed.1)⟩

/-- II-II.5.3, s. c.. The counterargument compares mortal sin opposed to charity with deliberate rejection of one article opposed to faith. -/
theorem one_contrary_rejection_can_violate_a_disposition_that_requires_unrestricted_assent
    {C : Type}
    (proposed assents : C → Prop)
    (denied : C)
    (article : proposed denied)
    (rejects : ¬ assents denied) :
    ¬ (∀ c, proposed c → assents c) := fun h => rejects (h denied article)

/-- II-II.5.3, ad 1. The reply distinguishes judgments based on the individual’s own selection from adherence to the First Truth as rule. -/
theorem sharing_a_proposition_need_not_mean_sharing_the_grounds_for_its_acceptance
    {P C G : Type}
    (accepts : P → C → Prop)
    (ground : P → C → G)
    (faithful dissenter : P)
    (claim : C)
    (agreement : accepts faithful claim ∧ accepts dissenter claim)
    (differingGrounds : ground faithful claim ≠ ground dissenter claim) :
    ∃ c, accepts faithful c ∧ accepts dissenter c ∧ ground faithful c ≠ ground dissenter c := ⟨claim, agreement.1, agreement.2, differingGrounds⟩

/-- II-II.5.3, ad 2. Aquinas distinguishes the several middle terms of geometry from the common ground of assent to the articles of faith. -/
theorem different_proofs_can_make_one_geometrical_conclusion_accessible_without_the_other
    {C M : Type}
    (middle : C → M)
    (grasped : M → Prop)
    (provedByKnownMiddle : C → Prop)
    (one another : C)
    (firstMiddle : grasped (middle one))
    (otherUnavailable : ¬ grasped (middle another))
    (modeledProof : ∀ c, provedByKnownMiddle c ↔ grasped (middle c)) :
    provedByKnownMiddle one ∧ ¬ provedByKnownMiddle another := ⟨(modeledProof one).2 firstMiddle, fun h => otherUnavailable ((modeledProof another).1 h)⟩

/-- II-II.5.3, ad 3. Aquinas distinguishes the different motives close to each command from the one end of perfect obedience described with James 2. -/
theorem carrying_out_a_particular_command_with_a_proximate_motive_need_not_establish_perfect_obedience
    {C : Type}
    (commanded keeps : C → Prop)
    (perfectObedience : Prop)
    (first second : C)
    (particular : keeps first)
    (requirement : commanded second)
    (failure : ¬ keeps second)
    (completeness : perfectObedience → ∀ c, commanded c → keeps c) :
    keeps first ∧ ¬ perfectObedience := ⟨particular, fun h => failure (completeness h second requirement)⟩

/-- II-II.5.4, arg. 1. The objection supposes that the measure of faith depends only on its common range of articles. -/
theorem a_measure_based_only_on_an_identical_range_of_objects_would_be_equal
    {P K M : Type}
    (rangeOfObjects : P → K)
    (quantity : K → M)
    (first second : P)
    (sharedRange : rangeOfObjects first = rangeOfObjects second) :
    quantity (rangeOfObjects first) = quantity (rangeOfObjects second) := congrArg quantity sharedRange

/-- II-II.5.4, arg. 2. The objection infers equality of faith from the later believers’ identical supreme authority. -/
theorem measuring_faith_only_by_which_authority_is_highest_would_leave_no_comparative_difference
    {P R : Type}
    (highestAuthority : P → R)
    (firstTruth : R)
    (first second : P)
    (firstSubject : highestAuthority first = firstTruth)
    (secondSubject : highestAuthority second = firstTruth) :
    highestAuthority first = highestAuthority second := firstSubject.trans secondSubject.symm

/-- II-II.5.4, arg. 3. The objection analogizes infused faith to natural understanding of principles and assumes the same rule of distribution. -/
theorem equal_participation_in_a_principle_would_transfer_only_given_an_analogy_about_the_gifts_distribution
    {P G : Type}
    (naturalMeasure giftMeasure : P → G)
    (first second : P)
    (nature : naturalMeasure first = naturalMeasure second)
    (analogy : ∀ p q, naturalMeasure p = naturalMeasure q → giftMeasure p = giftMeasure q) :
    giftMeasure first = giftMeasure second := analogy first second nature

/-- II-II.5.4, s. c.. Aquinas compares Christ’s description of Peter in Matthew 14 with his description of the woman in Matthew 15. -/
theorem the_matthean_contrast_between_little_and_great_faith_supplies_two_distinguished_cases
    {P : Type}
    (little great : P → Prop)
    (peter woman : P)
    (peterText : little peter)
    (womanText : great woman)
    (opposedDescriptions : ∀ p, little p → ¬ great p) :
    peter ≠ woman := by
  intro same
  subst woman
  exact opposedDescriptions peter peterText womanText

/-- II-II.5.4, ad 1. The reply distinguishes obstinate disbelief from not having explicitly considered every article one stands ready to believe. -/
theorem readiness_to_accept_every_article_is_compatible_with_unequal_explicit_knowledge
    {P C : Type}
    (ready explicit : P → C → Prop)
    (teacher learner : P)
    (detail : C)
    (commonReadiness : ∀ c, ready teacher c ∧ ready learner c)
    (taught : explicit teacher detail)
    (unconsidered : ¬ explicit learner detail) :
    (ready teacher detail ∧ ready learner detail) ∧ ¬ (explicit teacher detail ↔ explicit learner detail) := ⟨commonReadiness detail, fun h => unconsidered (h.1 taught)⟩

/-- II-II.5.4, ad 2. Aquinas allows equally absolute priority for the First Truth together with differing certainty and devotion of different believers. -/
theorem preferring_one_authority_above_all_others_leaves_open_the_firmness_of_adhesion
    {P G D : Type}
    (highest : P → G)
    (devotion : P → D)
    (first second : P)
    (firstTruth : G)
    (oneAuthority : highest first = firstTruth ∧ highest second = firstTruth)
    (intensity : devotion first ≠ devotion second) :
    highest first = highest second ∧ devotion first ≠ devotion second := ⟨oneAuthority.1.trans oneAuthority.2.symm, intensity⟩

/-- II-II.5.4, ad 3. The reply assigns natural first principles and a specially given grace to different grounds of distribution. -/
theorem equal_human_nature_does_not_require_equal_participation_in_a_gratuitous_gift
    {P N G : Type}
    (nature : P → N)
    (measureOfGift : P → G)
    (first second : P)
    (sharedNature : nature first = nature second)
    (differentGift : measureOfGift first ≠ measureOfGift second) :
    ¬ (∀ p q, nature p = nature q → measureOfGift p = measureOfGift q) := fun h => differentGift (h first second sharedNature)

end Aquinas.SubjectsOfFaithDisputed
