import Scholasticism.Aquinas.UnderstandingDisputed

namespace Aquinas.UnderstandingAndJudgmentDisputed

/-- II-II.8.5, arg. 1. The objection reads Augustine on understanding running ahead of a slow or absent affection and takes such understanding as the gift. -/
theorem intellectual_light_with_lagging_affection_challenges_identification_of_every_insight_with_sanctifying_grace
    {P : Type}
    (understanding affectionInOrder sanctifyingGrace : P → Prop)
    (thinker : P)
    (illumination : understanding thinker)
    (laggingWill : ¬ affectionInOrder thinker)
    (graceRule : ∀ p, sanctifyingGrace p → affectionInOrder p) :
    ∃ p, understanding p ∧ ¬ sanctifyingGrace p := ⟨thinker, illumination, fun h => laggingWill (graceRule thinker h)⟩

/-- II-II.8.5, arg. 2. The objection takes understanding required for prophecy in Daniel to be the full gift and invokes the prophets disavowed in Matthew. -/
theorem identifying_prophetic_interpretation_with_the_gift_would_give_a_counterexample_from_prophecy_without_grace
    {P : Type}
    (prophesies understandingGift sanctifyingGrace : P → Prop)
    (prophet : P)
    (mattheanCase : prophesies prophet ∧ ¬ sanctifyingGrace prophet)
    (danielReading : ∀ p, prophesies p → understandingGift p) :
    ¬ (∀ p, understandingGift p → sanctifyingGrace p) := fun h => mattheanCase.2 (h prophet (danielReading prophet mattheanCase.1))

/-- II-II.8.5, arg. 3. The objection treats the correspondence of understanding with faith as universal accompaniment and supposes faith without sanctifying grace. -/
theorem if_all_faith_entails_the_corresponding_gift_then_unformed_faith_supplies_the_objection
    {P : Type}
    (faith understandingGift sanctifyingGrace : P → Prop)
    (believer : P)
    (unformed : faith believer ∧ ¬ sanctifyingGrace believer)
    (correspondence : ∀ p, faith p → understandingGift p) :
    ∃ p, understandingGift p ∧ ¬ sanctifyingGrace p := ⟨believer, correspondence believer unformed.1, unformed.2⟩

/-- II-II.8.5, s. c.. Aquinas combines John 6 on hearing and learning from the Father with a reading of the gift as penetrating what is heard. -/
theorem coming_to_christ_links_the_gift_to_grace_under_a_johannine_interpretation
    {P : Type}
    (gift learnsFromFather comesToChrist inGrace : P → Prop)
    (gregory : ∀ p, gift p → learnsFromFather p)
    (john : ∀ p, learnsFromFather p → comesToChrist p)
    (unionWithChrist : ∀ p, comesToChrist p → inGrace p) :
    ∀ p, gift p → inGrace p := fun p h => unionWithChrist p (john p (gregory p h))

/-- II-II.8.5, ad 1. The reply reads Augustine as speaking broadly of intellectual illumination and identifies right assessment of the end as a further condition. -/
theorem a_particular_illumination_can_fall_short_of_right_estimation_of_the_last_end
    {P : Type}
    (illuminated judgesEndRightly completeGift : P → Prop)
    (thinker : P)
    (light : illuminated thinker)
    (disorderedEnd : ¬ judgesEndRightly thinker)
    (fullerGift : ∀ p, completeGift p → judgesEndRightly p) :
    ∃ p, illuminated p ∧ ¬ completeGift p := ⟨thinker, light, fun h => disorderedEnd (fullerGift thinker h)⟩

/-- II-II.8.5, ad 2. Aquinas allows a prophetic illumination about a particular message without the right estimation of the last end that constitutes the gift. -/
theorem understanding_a_prophetic_disclosure_has_a_different_object_from_right_judgment_of_ones_end
    {P C : Type}
    (understandsMessage : P → C → Prop)
    (rightlyEstimatesEnd : P → Prop)
    (speaker : P)
    (vision : C)
    (interpretation : understandsMessage speaker vision)
    (wrongEnd : ¬ rightlyEstimatesEnd speaker) :
    ¬ (∀ p c, understandsMessage p c → rightlyEstimatesEnd p) := fun h => wrongEnd (h speaker vision interpretation)

/-- II-II.8.5, ad 3. The reply distinguishes faith as assent from the gift as inward perception of truth regarding the end, for which Aquinas requires grace. -/
theorem assenting_to_a_proposed_teaching_need_not_include_right_perception_of_the_end
    {P : Type}
    (assents inGrace perceivesEndRightly : P → Prop)
    (believer : P)
    (faith : assents believer)
    (unformed : ¬ inGrace believer)
    (higherPerception : ∀ p, perceivesEndRightly p → inGrace p) :
    ∃ p, assents p ∧ ¬ perceivesEndRightly p := ⟨believer, faith, fun h => unformed (higherPerception believer h)⟩

/-- II-II.8.6, arg. 1. The objection takes ignorance, dullness, folly and rashness as indistinguishable and treats sameness of opposite as implying sameness of gift. -/
theorem identifying_the_opposed_defects_would_identify_gifts_only_under_a_rule_about_opposites
    {G F : Type}
    (contrary : G → F)
    (understanding wisdom : G)
    (sameDefect : contrary understanding = contrary wisdom)
    (uniqueness : ∀ g h, contrary g = contrary h → g = h) :
    understanding = wisdom := uniqueness understanding wisdom sameDefect

/-- II-II.8.6, arg. 2. The objection transfers the character of the natural intellectual habit to the gift and treats either natural understanding or faith as sufficient. -/
theorem a_restriction_to_naturally_self_evident_principles_would_leave_no_distinct_subject_for_the_gift
    {C : Type}
    (availableToNature assentedByFaith distinctByThatDivision : C → Prop)
    (content : C)
    (eitherClass : availableToNature content ∨ assentedByFaith content)
    (naturalClass : ∀ c, availableToNature c → ¬ distinctByThatDivision c)
    (revealedClass : ∀ c, assentedByFaith c → ¬ distinctByThatDivision c) :
    ¬ distinctByThatDivision content := eitherClass.elim (naturalClass content) (revealedClass content)

/-- II-II.8.6, arg. 3. The objection reasons from the speculative and practical scope of the gift under a classification based solely on domain. -/
theorem coverage_of_both_domains_would_imply_total_coverage_only_if_domain_exhausted_the_differences
    {C : Type}
    (speculative practical coveredByUnderstanding : C → Prop)
    (domains : ∀ c, speculative c ∨ practical c)
    (allSpeculative : ∀ c, speculative c → coveredByUnderstanding c)
    (allPractical : ∀ c, practical c → coveredByUnderstanding c) :
    ∀ c, coveredByUnderstanding c := fun c => (domains c).elim (allSpeculative c) (allPractical c)

/-- II-II.8.6, s. c.. Aquinas uses Isaiah’s enumeration together with the principle that genuine counting requires distinction. -/
theorem distinct_positions_in_a_faithful_enumeration_distinguish_the_gifts
    {G I : Type}
    (entry : G → I)
    (understanding wisdom : G)
    (enumeratedApart : entry understanding ≠ entry wisdom) :
    understanding ≠ wisdom := fun h => enumeratedApart (congrArg entry h)

/-- II-II.8.6, ad 1. Aquinas interprets Gregory by distinguishing dullness, folly, ignorance and rashness according to the operation impaired. Each named defect corresponds to its own gift. -/
inductive Gift where
  | understanding | wisdom | knowledge | counsel
  deriving DecidableEq
inductive Defect where
  | dullness | folly | ignorance | rashness
  deriving DecidableEq

def corrects : Gift → Defect
  | .understanding => .dullness
  | .wisdom => .folly
  | .knowledge => .ignorance
  | .counsel => .rashness

theorem the_four_intellectual_gifts_address_four_distinct_defects :
    (∀ g h, corrects g = corrects h → g = h) ∧ (∀ d, ∃ g, corrects g = d) := by
  constructor
  · intro g h
    cases g <;> cases h <;> simp [corrects]
  · intro d
    cases d with
    | dullness => exact ⟨.understanding, rfl⟩
    | folly => exact ⟨.wisdom, rfl⟩
    | ignorance => exact ⟨.knowledge, rfl⟩
    | rashness => exact ⟨.counsel, rfl⟩

/-- II-II.8.6, ad 2. Aquinas distinguishes assent to the principles of revealed cognition from penetration of what they say. -/
theorem one_revealed_principle_can_be_assented_to_and_understood_in_respect_of_its_meaning
    {P C : Type}
    (assents graspsMeaning : P → C → Prop)
    (believer : P)
    (article : C)
    (faith : assents believer article)
    (understanding : graspsMeaning believer article) :
    ∃ c, assents believer c ∧ graspsMeaning believer c := ⟨article, faith, understanding⟩

/-- II-II.8.6, ad 3. The reply distinguishes apprehending the terms of a practical or speculative proposal from judging it. -/
theorem apprehension_can_extend_to_both_domains_without_exhausting_acts_of_judgment
    {A : Type}
    (apprehension makesJudgment speculative practical : A → Prop)
    (first second assessment : A)
    (theoretical : apprehension first ∧ speculative first)
    (operative : apprehension second ∧ practical second)
    (otherAct : makesJudgment assessment ∧ ¬ apprehension assessment) :
    (∃ a, apprehension a ∧ speculative a) ∧ (∃ a, apprehension a ∧ practical a) ∧ ¬ (∀ a, makesJudgment a → apprehension a) := ⟨⟨first, theoretical⟩, ⟨second, operative⟩, fun h => otherAct.2 (h assessment otherAct.1)⟩

/-- II-II.8.7, arg. 1. The objection assigns purity to affection and the gift to intellect and supposes that correspondence requires belonging to the same faculty. -/
theorem a_strictly_affective_reading_of_every_purity_would_exclude_the_intellectual_gift_from_the_beatitude
    {G F : Type}
    (facultyOf : G → F)
    (corresponds : G → G → Prop)
    (understanding purity : G)
    (different : facultyOf understanding ≠ facultyOf purity)
    (samePower : ∀ g h, corresponds g h → facultyOf g = facultyOf h) :
    ¬ corresponds understanding purity := fun h => different (samePower understanding purity h)

/-- II-II.8.7, arg. 2. The objection invokes Peter’s statement in Acts that hearts are purified through faith and treats purification as acquiring purity. -/
theorem the_testimony_in_acts_supplies_a_reason_to_associate_purity_with_faith
    {P : Type}
    (purifiedByFaith obtainsPurity : P → Prop)
    (hearer : P)
    (peter : purifiedByFaith hearer)
    (effect : ∀ p, purifiedByFaith p → obtainsPurity p) :
    ∃ p, purifiedByFaith p ∧ obtainsPurity p := ⟨hearer, peter, effect hearer peter⟩

/-- II-II.8.7, arg. 3. The objection grants present operation of the gifts and denies the presence of complete beatific vision in ordinary earthly life. -/
theorem requiring_complete_present_fulfillment_would_exclude_a_beatitude_promising_future_vision
    {B : Type}
    (fulfilledNow correspondsToGift : B → Prop)
    (promisedVision : B)
    (future : ¬ fulfilledNow promisedVision)
    (timingRule : ∀ b, correspondsToGift b → fulfilledNow b) :
    ¬ correspondsToGift promisedVision := fun h => future (timingRule promisedVision h)

/-- II-II.8.7, s. c.. Aquinas cites Augustine on the sixth operation of the Spirit and a purified eye able to see. -/
theorem augustine_connects_a_purified_eye_with_receptivity_to_the_promised_vision
    {P : Type}
    (purifiedEye disposedToVision : P → Prop)
    (person : P)
    (beatitude : purifiedEye person)
    (augustinianReading : ∀ p, purifiedEye p → disposedToVision p) :
    ∃ p, purifiedEye p ∧ disposedToVision p := ⟨person, beatitude, augustinianReading person beatitude⟩

/-- II-II.8.7, ad 1. Aquinas answers the objections collectively by distinguishing preparatory purity and a beginning of vision from the perfect vision to come. -/
theorem a_present_beginning_can_be_related_to_the_future_fulfillment_it_does_not_yet_realize
    {T : Type}
    (beginningOfVision fullVision : T → Prop)
    (now future : T)
    (presentState : beginningOfVision now ∧ ¬ fullVision now)
    (fulfillment : fullVision future) :
    (∃ t, beginningOfVision t ∧ ¬ fullVision t) ∧ ∃ t, fullVision t := ⟨⟨now, presentState⟩, future, fulfillment⟩

/-- II-II.8.8, arg. 1. The objection reads Isaiah’s progression from belief to understanding and assumes the same meaning for faith in both directions. -/
theorem if_fruit_were_a_single_asymmetric_relation_the_prior_fruit_of_faith_could_not_reverse_it
    {G : Type}
    (fruitOf : G → G → Prop)
    (understanding faith : G)
    (isaiah : fruitOf understanding faith)
    (asymmetry : ∀ x y, fruitOf x y → ¬ fruitOf y x) :
    ¬ fruitOf faith understanding := asymmetry understanding faith isaiah

/-- II-II.8.8, arg. 2. The objection takes faith as foundation and gives every fruit temporal or explanatory subsequence. -/
theorem the_foundational_priority_of_faith_would_exclude_its_being_a_later_fruit_in_the_same_respect
    {G : Type}
    (precedes fruitOf : G → G → Prop)
    (faith understanding : G)
    (foundation : precedes faith understanding)
    (fruitFollows : ∀ x y, fruitOf x y → ¬ precedes x y) :
    ¬ fruitOf faith understanding := fun h => fruitFollows faith understanding h foundation

/-- II-II.8.8, arg. 3. The objection contrasts a plurality of intellectual gifts with a single fruit named faith, questioning an exclusive correspondence. -/
theorem a_single_intellectual_fruit_cannot_supply_an_exclusive_one_to_one_pairing_for_every_intellectual_gift
    {G F : Type}
    (assigned : G → F)
    (understanding wisdom : G)
    (faith : F)
    (first : assigned understanding = faith)
    (second : assigned wisdom = faith)
    (different : understanding ≠ wisdom) :
    ¬ (∀ x y, assigned x = assigned y → x = y) := fun h => different (h understanding wisdom (first.trans second.symm))

/-- II-II.8.8, s. c.. Aquinas joins the maxim about fruit as end with a gloss on faith as certainty about invisible things. -/
theorem the_fruit_named_faith_can_be_read_as_the_certainty_toward_which_understanding_is_ordered
    {G E : Type}
    (orderedTo bearsFruit : G → E → Prop)
    (understanding : G)
    (certainty : E)
    (gloss : orderedTo understanding certainty)
    (fruitRule : ∀ g e, orderedTo g e → bearsFruit g e) :
    bearsFruit understanding certainty := fruitRule understanding certainty gloss

/-- II-II.8.8, ad 1. The reply distinguishes the believing virtue prior to fuller understanding from the certainty that follows upon such understanding. -/
theorem faith_as_a_virtue_and_the_certainty_named_its_fruit_can_occupy_different_positions
    {S : Type}
    (preparesFor : S → S → Prop)
    (virtue understanding certainty : S)
    (beliefFirst : preparesFor virtue understanding)
    (fruit : preparesFor understanding certainty)
    (senses : virtue ≠ certainty) :
    ∃ x y z, x ≠ z ∧ preparesFor x y ∧ preparesFor y z := ⟨virtue, understanding, certainty, senses, beliefFirst, fruit⟩

/-- II-II.8.8, ad 2. Aquinas locates some understanding before belief and more perfected understanding afterwards before the fruit of certainty. -/
theorem grasping_the_proposal_precedes_assent_while_a_deeper_grasp_can_follow_it
    {S : Type}
    (precedes : S → S → Prop)
    (firstGrasp assent fullGrasp certainty : S)
    (wordUnderstood : precedes firstGrasp assent)
    (deeperKnowledge : precedes assent fullGrasp)
    (firmness : precedes fullGrasp certainty)
    (transitive : ∀ x y z, precedes x y → precedes y z → precedes x z) :
    precedes firstGrasp fullGrasp ∧ precedes assent certainty := ⟨transitive firstGrasp assent fullGrasp wordUnderstood deeperKnowledge, transitive assent fullGrasp certainty deeperKnowledge firmness⟩

/-- II-II.8.8, ad 3. Aquinas distinguishes practical counsel ordered beyond its own act from speculative gifts that can reach their end in certainty. -/
theorem several_speculative_gifts_can_share_certainty_as_their_fruit
    {G F : Type}
    (mayYield : G → F → Prop)
    (wisdom understanding knowledge : G)
    (certainty : F)
    (speculation : mayYield wisdom certainty ∧ mayYield understanding certainty ∧ mayYield knowledge certainty)
    (distinctGifts : wisdom ≠ understanding) :
    ∃ f, mayYield wisdom f ∧ mayYield understanding f ∧ mayYield knowledge f ∧ wisdom ≠ understanding := ⟨certainty, speculation.1, speculation.2.1, speculation.2.2, distinctGifts⟩

end Aquinas.UnderstandingAndJudgmentDisputed
