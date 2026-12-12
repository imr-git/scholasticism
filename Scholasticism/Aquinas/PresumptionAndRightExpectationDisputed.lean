import Scholasticism.Aquinas.DespairAndParticularJudgmentDisputed
import Scholasticism.Aquinas.HopePresumption

namespace Aquinas.PresumptionAndRightExpectationDisputed

/-- II-II.21.1, arg. 1. The objection compares human with divine power and takes the smaller power to be the graver ground for excessive confidence. -/
theorem the_weaker_power_comparison_ranks_two_errors_only_if_gravity_tracks_the_weakness_of_the_power
    {P A : Type}
    (weaker : P → P → Prop)
    (presumesOn : A → P)
    (graver : A → A → Prop)
    (human divine : P)
    (selfConfidence excessiveClaim : A)
    (humanLimit : weaker human divine)
    (humanGround : presumesOn selfConfidence = human)
    (divineGround : presumesOn excessiveClaim = divine)
    (comparison : ∀ a b, weaker (presumesOn a) (presumesOn b) → graver a b) :
    graver selfConfidence excessiveClaim := comparison selfConfidence excessiveClaim (humanGround ▸ divineGround ▸ humanLimit)

/-- II-II.21.1, arg. 2. The objection takes Augustine’s account of self-love as a source of faults to favor the form of presumption that relies on oneself. -/
theorem the_objection_from_self_love_requires_treating_it_as_peculiar_to_self_reliant_presumption
    {A : Type}
    (rootedInSelfLove selfReliant productiveOfFaults : A → Prop)
    (act : A)
    (selfLove : rootedInSelfLove act)
    (exclusivity : ∀ a, rootedInSelfLove a → selfReliant a)
    (sourceOfFaults : ∀ a, rootedInSelfLove a → productiveOfFaults a) :
    selfReliant act ∧ productiveOfFaults act := ⟨exclusivity act selfLove, sourceOfFaults act selfLove⟩

/-- II-II.21.1, arg. 3. The objection argues from the mutable good to which a sinner turns to human power as the ground of presumption. -/
theorem the_inference_to_a_mutable_ground_requires_identifying_the_good_desired_with_the_power_relied_upon
    {A G : Type}
    (desired ground : A → G)
    (mutable : G → Prop)
    (act : A)
    (conversion : mutable (desired act))
    (identification : ground act = desired act) :
    mutable (ground act) := identification ▸ conversion

/-- II-II.21.1, s. c.. The sed contra compares contempt for mercy in despair with contempt for justice in presumption. -/
theorem divine_justice_and_mercy_allow_two_faults_to_concern_the_same_god_under_different_respects
    {A P R : Type}
    (concerns : A → P → R → Prop)
    (despair presumption : A)
    (god : P)
    (mercy justice : R)
    (despairRelation : concerns despair god mercy)
    (presumptionRelation : concerns presumption god justice)
    (distinctRespects : mercy ≠ justice) :
    ∃ p r s, concerns despair p r ∧ concerns presumption p s ∧ r ≠ s := ⟨god, mercy, justice, despairRelation, presumptionRelation, distinctRespects⟩

/-- II-II.21.1, ad 1. Aquinas treats as unsuitable the expected effect ascribed to divine power and distinguishes that claim from magnifying one’s own ability. -/
theorem a_claim_about_divine_aid_can_be_misplaced_even_when_the_divine_power_itself_is_not_limited
    {G : Type}
    (claimed fittingToDivineOrder : G → Prop)
    (requestedOutcome : G)
    (reliance : claimed requestedOutcome)
    (unsuitable : ¬ fittingToDivineOrder requestedOutcome) :
    ¬ (∀ g, claimed g → fittingToDivineOrder g) := Aquinas.HopePresumption.relying_on_aid_does_not_entail_warrant_for_any_requested_outcome claimed fittingToDivineOrder requestedOutcome reliance unsuitable

/-- II-II.21.1, ad 2. The reply distinguishes the good desired for oneself from the helper on whom one presumes. -/
theorem desire_of_ones_own_good_can_underlie_a_claim_about_what_another_will_provide
    {P G : Type}
    (wantsForSelf : P → G → Prop)
    (expectsFrom : P → P → G → Prop)
    (person other : P)
    (good : G)
    (selfInterest : wantsForSelf person good)
    (expectation : expectsFrom person other good)
    (distinct : person ≠ other) :
    ¬ (∀ p q g, wantsForSelf p g → expectsFrom p q g → p = q) := fun h => distinct (h person other good selfInterest expectation)

/-- II-II.21.1, ad 3. Aquinas distinguishes the mutable good one wants from the violation of truth in attributing an unsuitable outcome to God. -/
theorem the_desired_private_good_and_a_false_attribution_about_divine_power_belong_to_one_act
    {A : Type}
    (seeksPrivateGood misattributesToGod departsFromTruth : A → Prop)
    (act : A)
    (desire : seeksPrivateGood act)
    (judgment : misattributesToGod act)
    (truth : ∀ a, misattributesToGod a → departsFromTruth a) :
    ∃ a, seeksPrivateGood a ∧ departsFromTruth a := ⟨act, desire, truth act judgment⟩

/-- II-II.21.2, arg. 1. Judith 9 uses a word rendered presume in prayer. The objector takes this usage to be the same as the fault under discussion. -/
theorem the_word_in_judith_would_acquit_presumption_as_a_fault_only_if_the_two_senses_were_identical
    {A : Type}
    (fittingPetition calledPresumption faulty : A → Prop)
    (prayer : A)
    (judith : calledPresumption prayer ∧ fittingPetition prayer)
    (admissibility : ∀ a, fittingPetition a → ¬ faulty a) :
    ¬ (∀ a, calledPresumption a → faulty a) := fun h => admissibility prayer judith.2 (h prayer judith.1)

/-- II-II.21.2, arg. 2. The objection takes presumption as an excessive quantity of hope placed in a power and mercy without limit. -/
theorem the_argument_from_infinite_mercy_excludes_excess_in_reliance_if_excess_means_only_trusting_the_helper_too_much
    {A : Type}
    (exceedsDivinePower presumptuous : A → Prop)
    (act : A)
    (infinity : ¬ exceedsDivinePower act)
    (quantitativeReading : ∀ a, presumptuous a → exceedsDivinePower a) :
    ¬ presumptuous act := fun h => infinity (quantitativeReading act h)

/-- II-II.21.2, arg. 3. Lombard’s discussion of Adam is read as mitigating a wrong through hope of pardon. The objection applies this to presumption itself. -/
theorem the_lombard_objection_requires_equating_every_hope_of_pardon_with_presumption
    {A : Type}
    (hopesPardon mitigates countsAsPresumption : A → Prop)
    (caseOfAdam : A)
    (lombard : hopesPardon caseOfAdam ∧ mitigates caseOfAdam)
    (identification : ∀ a, hopesPardon a → countsAsPresumption a) :
    ∃ a, countsAsPresumption a ∧ mitigates a := ⟨caseOfAdam, identification caseOfAdam lombard.1, lombard.2⟩

/-- II-II.21.2, s. c.. The article appeals to its inclusion among the kinds treated at II–II.14.2. -/
theorem the_previous_classification_of_presumption_as_an_offense_against_the_spirit_entails_its_being_a_fault
    {A : Type}
    (offenseAgainstSpirit fault : A → Prop)
    (presumption : A)
    (earlierClassification : offenseAgainstSpirit presumption)
    (genus : ∀ a, offenseAgainstSpirit a → fault a) :
    fault presumption := genus presumption earlierClassification

/-- II-II.21.2, ad 1. The reply treats the wording in Judith as legitimate hope in something beyond human means, measured against the divine giver. -/
theorem what_exceeds_human_power_can_still_be_a_fitting_object_of_the_hope_expressed_by_judith
    {G : Type}
    (withinHumanPower attainableWithDivineHelp promised fittingObject : G → Prop)
    (good : G)
    (humanLimit : ¬ withinHumanPower good)
    (divineAid : attainableWithDivineHelp good)
    (promise : promised good)
    (dueOrder : ∀ g, attainableWithDivineHelp g → promised g → fittingObject g) :
    ∃ g, fittingObject g ∧ ¬ withinHumanPower g := ⟨good, dueOrder good divineAid promise, humanLimit⟩

/-- II-II.21.2, ad 2. The reply locates excess in expecting something unsuitable from God. The prior case of pardon expected without repentance instantiates the point. -/
theorem the_flaw_in_the_expectation_is_the_condition_omitted_from_the_order_of_pardon
    {P : Type}
    (receivesPardon repents expectsPardon : P → Prop)
    (person : P)
    (claim : expectsPardon person)
    (omittedCondition : ¬ repents person)
    (pardonOrder : ∀ p, receivesPardon p → repents p) :
    expectsPardon person ∧ ¬ receivesPardon person := Aquinas.HopePresumption.pardon_with_repentance_does_not_warrant_pardon_without_it receivesPardon repents expectsPardon person claim omittedCondition pardonOrder

/-- II-II.21.2, ad 3. Aquinas distinguishes intending to continue in sin while expecting pardon from intending to cease and repent. -/
theorem different_resolutions_about_repentance_distinguish_acts_that_both_involve_hope_of_pardon
    {A : Type}
    (expectsPardon intendsRepentance : A → Prop)
    (persistent repentant : A)
    (commonExpectation : expectsPardon persistent ∧ expectsPardon repentant)
    (differentResolutions : ¬ intendsRepentance persistent ∧ intendsRepentance repentant) :
    ¬ (∀ a b, expectsPardon a → expectsPardon b → (intendsRepentance a ↔ intendsRepentance b)) := fun h => differentResolutions.1 ((h persistent repentant commonExpectation.1 commonExpectation.2).2 differentResolutions.2)

/-- II-II.21.3, arg. 1. The objector appeals to Wisdom 17 on a disturbed conscience and fear as a help to presumption. -/
theorem the_objection_from_wisdom_depends_on_reading_a_frightened_expectation_as_presumption_in_the_proper_sense
    {A : Type}
    (expectationOfEvil calledPresumption disorderedFear : A → Prop)
    (act : A)
    (wisdom : expectationOfEvil act ∧ calledPresumption act)
    (fearReading : ∀ a, expectationOfEvil a → disorderedFear a) :
    ∃ a, calledPresumption a ∧ disorderedFear a := ⟨act, wisdom.2, fearReading act wisdom.1⟩

/-- II-II.21.3, arg. 2. The objection compares movement toward an object with movement away and uses this direction alone to measure opposition. -/
theorem distance_by_generic_direction_would_oppose_a_positive_expectation_more_to_fear_than_to_hope
    {A D : Type}
    (direction : A → D)
    (presumption hope fear : A)
    (approach : direction presumption = direction hope)
    (withdrawal : direction hope ≠ direction fear) :
    direction presumption ≠ direction fear := fun h => withdrawal (approach.symm.trans h)

/-- II-II.21.3, arg. 3. The objector argues from loss of the whole movement of fear and loss only of hope’s order to a ranking of the oppositions. -/
theorem total_exclusion_of_fear_would_decide_the_objection_only_if_its_extent_measured_all_opposition
    {A : Type}
    (totallyExcludes removesOrderOf moreOpposedToThanHope : A → A → Prop)
    (presumption fear hope : A)
    (fearExcluded : totallyExcludes presumption fear)
    (hopeQualified : removesOrderOf presumption hope)
    (ranking : ∀ x y, totallyExcludes x y → removesOrderOf x hope → moreOpposedToThanHope x y) :
    moreOpposedToThanHope presumption fear := ranking presumption fear fearExcluded hopeQualified

/-- II-II.21.3, s. c.. The contrary extremes are compared to cowardice and audacity in relation to courage. The application uses presumption’s opposition to despair. -/
theorem the_analogy_with_cowardice_and_audacity_pairs_two_vices_in_opposition_to_one_virtue
    {F V : Type}
    (opposedExtremes : F → F → Prop)
    (contraryTo : F → V → Prop)
    (presumption despair : F)
    (hope : V)
    (twoExtremes : opposedExtremes presumption despair)
    (deficit : contraryTo despair hope)
    (extremesRule : ∀ x y v, opposedExtremes x y → contraryTo y v → contraryTo x v) :
    contraryTo presumption hope := extremesRule presumption despair hope twoExtremes deficit

/-- II-II.21.3, ad 1. The reply reads the term in Wisdom as extended to an evil just as the language of hope can be extended outside its proper object. -/
theorem a_transferred_use_of_presumption_about_an_evil_does_not_change_its_proper_good_directed_description
    {A : Type}
    (namedPresumptively desiredGood strictPositiveExpectation : A → Prop)
    (anxious : A)
    (extendedUse : namedPresumptively anxious)
    (fearedEvil : ¬ desiredGood anxious)
    (properSense : ∀ a, strictPositiveExpectation a → desiredGood a) :
    ¬ (∀ a, namedPresumptively a → strictPositiveExpectation a) := fun h => fearedEvil (properSense anxious (h anxious extendedUse))

/-- II-II.21.3, ad 2. Aquinas invokes contraries in the same genus. Shared reliance is consistent with opposition under right and disordered expectation. -/
theorem fear_differs_in_the_genus_of_movement_while_presumption_and_hope_differ_in_its_order
    {A G : Type}
    (reliesOn : A → G)
    (ordered : A → Prop)
    (hope presumption : A)
    (common : reliesOn hope = reliesOn presumption)
    (rectitude : ordered hope)
    (excess : ¬ ordered presumption) :
    reliesOn hope = reliesOn presumption ∧ hope ≠ presumption := Aquinas.HopePresumption.hope_and_presumption_can_share_an_object_while_differing_in_order reliesOn ordered hope presumption common rectitude excess

/-- II-II.21.3, ad 3. The reply distinguishes the general movement of expectation retained in presumption from the right order needed for theological hope. -/
theorem exclusion_of_hope_as_virtue_need_not_remove_the_generic_expectation_of_a_good
    {A : Type}
    (expectsGood rightlyOrdered virtuousHope : A → Prop)
    (presumption : A)
    (expectation : expectsGood presumption)
    (excess : ¬ rightlyOrdered presumption)
    (virtue : ∀ a, virtuousHope a → rightlyOrdered a) :
    ∃ a, expectsGood a ∧ ¬ virtuousHope a := ⟨presumption, expectation, fun h => excess (virtue presumption h)⟩

/-- II-II.21.4, arg. 1. The objector contrasts the misery on which mercy bears with the glory sought in vainglory. -/
theorem the_mercy_objection_concerns_the_need_of_the_recipient_and_treats_it_as_incompatible_with_seeking_display
    {P : Type}
    (needsMercy seeksDisplay : P → Prop)
    (recipient : P)
    (need : needsMercy recipient)
    (proposedExclusion : ∀ p, needsMercy p → ¬ seeksDisplay p) :
    ¬ seeksDisplay recipient := proposedExclusion recipient need

/-- II-II.21.4, arg. 2. The objection takes sadness as a source of despair and then singles out especially intense bodily pleasure as the cause of the opposite fault. -/
theorem the_argument_from_contrary_causes_requires_specific_additional_steps_from_sorrow_to_bodily_pleasure
    {C E : Type}
    (causes : C → E → Prop)
    (sorrow pleasure : C)
    (despair presumption : E)
    (earlierResult : causes sorrow despair)
    (contraryCauseRule : causes sorrow despair → causes pleasure presumption) :
    causes pleasure presumption := contraryCauseRule earlierResult

/-- II-II.21.4, arg. 3. The objection locates ignorance in taking the impossible as possible. This supplies one condition of the judgment. -/
theorem a_mistaken_estimate_supplies_a_cognitive_condition_without_alone_identifying_its_remote_motive
    {A : Type}
    (regardsImpossibleAsPossible mistaken ignorantInThisRespect : A → Prop)
    (estimate : ∀ a, regardsImpossibleAsPossible a → mistaken a)
    (cognitiveError : ∀ a, mistaken a → ignorantInThisRespect a) :
    ∀ a, regardsImpossibleAsPossible a → ignorantInThisRespect a := fun a h => cognitiveError a (estimate a h)

/-- II-II.21.4, s. c.. The Moralia names presumption of novelties under vainglory. The wording identifies a specified kind of undertaking. -/
theorem gregorys_daughter_of_vainglory_concerns_the_presumptuous_undertaking_of_novelties
    {A : Type}
    (undertakesNoveltyForDisplay gregorianPresumption : A → Prop)
    (act : A)
    (novelty : undertakesNoveltyForDisplay act)
    (gregory : ∀ a, undertakesNoveltyForDisplay a → gregorianPresumption a) :
    ∃ a, gregorianPresumption a ∧ undertakesNoveltyForDisplay a := ⟨act, gregory act novelty, novelty⟩

/-- II-II.21.4, ad arg.. The reply refers all objections to the two causal routes distinguished by the respondeo. -/
theorem the_collective_reply_distinguishes_vainglorious_display_from_a_proud_claim_on_divine_treatment
    {M G : Type}
    (motive : M → G)
    (display privilege : G)
    (selfReliance exceptionalClaim : M)
    (vainglory : motive selfReliance = display)
    (pride : motive exceptionalClaim = privilege)
    (motives : display ≠ privilege) :
    selfReliance ≠ exceptionalClaim := Aquinas.HopePresumption.overestimating_ones_own_power_differs_from_claiming_exceptional_treatment motive display privilege selfReliance exceptionalClaim vainglory pride motives

end Aquinas.PresumptionAndRightExpectationDisputed
