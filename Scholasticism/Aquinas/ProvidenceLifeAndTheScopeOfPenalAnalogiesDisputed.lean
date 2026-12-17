import Scholasticism.Aquinas.HonorMercyAndImpartialJudgmentDisputed
import Scholasticism.Aquinas.JusticeAndLife

namespace Aquinas.ProvidenceLifeAndTheScopeOfPenalAnalogiesDisputed

/-- II-II.64.1, arg. 1. The objection combines the Psalm on food given for living beings with Romans 13 on opposing divine ordinance. The inference assumes conservation must be understood without qualification. -/
theorem an_unrestricted_reading_of_providential_preservation_would_conflict_with_any_disposition_that_interrupts_an_individual_life
    {A : Type}
    (interruptsIndividualLife opposesProvidence prohibited : A → Prop)
    (act : A)
    (effect : interruptsIndividualLife act)
    (interpretation : ∀ a, interruptsIndividualLife a → opposesProvidence a)
    (romans : ∀ a, opposesProvidence a → prohibited a) :
    prohibited act := romans act (interpretation act effect)

/-- II-II.64.1, arg. 2. The objection treats life as the common term and infers identity of normative scope from that shared feature. -/
theorem sharing_life_with_other_organisms_does_not_settle_the_scope_of_the_human_precept_without_a_scope_premise
    {B : Type}
    (living underPrecept : B → Prop)
    (plant : B)
    (life : living plant)
    (scope : ∀ b, living b → underPrecept b) :
    underPrecept plant := scope plant life

/-- II-II.64.1, arg. 3. The objection adduces the penalty for damage to the neighbor’s animal. A penal consequence by itself establishes only the generic wrong under its premise. -/
theorem the_exodus_penalty_indicates_a_wrong_in_the_case_without_yet_identifying_which_ground_explains_the_wrong
    {C : Type}
    (citedPenalty wrongful : C → Prop)
    (caseInPoint : C)
    (exodus : citedPenalty caseInPoint)
    (penalPremise : ∀ c, citedPenalty c → wrongful c) :
    wrongful caseInPoint := penalPremise caseInPoint exodus

/-- II-II.64.1, s. c.. The contrary quotes The City of God on the intended referent of the prohibition. The theorem expresses Augustine’s interpretive restriction. -/
theorem augustines_reading_of_the_commandment_restricts_its_immediate_reference_to_human_life
    {B : Type}
    (immediateReferent human : B → Prop)
    (plant : B)
    (nonhuman : ¬ human plant)
    (augustine : ∀ b, immediateReferent b → human b) :
    ¬ immediateReferent plant := fun h => nonhuman (augustine plant h)

/-- II-II.64.1, ad 1. The reply distinguishes the end of providential conservation from indefinite preservation of every individual. The preceding Genesis proof supplies Aquinas’s two textual examples. -/
theorem providential_conservation_and_a_scriptural_food_grant_can_both_be_affirmed_in_aquinas_teleological_reading
    {K : Type}
    (grantedForFood : K → Prop)
    (plants animals : K)
    (genesisOne : grantedForFood plants)
    (genesisNine : grantedForFood animals)
    (distinction : plants ≠ animals) :
    ∃ x y, grantedForFood x ∧ grantedForFood y ∧ x ≠ y := Aquinas.JusticeAndLife.the_genesis_food_grants_include_two_different_scriptural_examples grantedForFood plants animals genesisOne genesisNine distinction

/-- II-II.64.1, ad 2. Aquinas distinguishes forms of life by rational self-direction. The proof tests the inference from the common term life and does not draw a practical permission from the hierarchy. -/
theorem common_possession_of_life_does_not_make_life_and_rational_self_direction_coextensive_in_aquinas_classification
    {B : Type}
    (lives rationalSelfDirection : B → Prop)
    (plant : B)
    (classification : lives plant ∧ ¬ rationalSelfDirection plant) :
    ¬ (∀ b, lives b → rationalSelfDirection b) := fun h => classification.2 (h plant classification.1)

/-- II-II.64.1, ad 3. Aquinas reads the Exodus property case through the loss suffered by the person whose goods were damaged, distinguishing the property ground from the prohibition of homicide. -/
theorem a_penalty_for_damaging_anothers_livestock_can_concern_an_injury_to_the_owner
    {C : Type}
    (damagesOwnersGoods propertyWrong homicide : C → Prop)
    (dispute : C)
    (loss : damagesOwnersGoods dispute)
    (propertyRule : ∀ c, damagesOwnersGoods c → propertyWrong c)
    (scope : ¬ homicide dispute) :
    propertyWrong dispute ∧ ¬ homicide dispute := ⟨propertyRule dispute loss, scope⟩

/-- II-II.64.2, arg. 1. The objection treats the prohibition in Matthew 13 as applying without distinction to every person represented by weeds. -/
theorem reading_matthews_parable_as_an_unrestricted_prohibition_would_cover_every_case_the_objection_assimilates_to_the_weeds
    {C : Type}
    (underParable prohibited : C → Prop)
    (caseInPoint : C)
    (comparison : underParable caseInPoint)
    (broadReading : ∀ c, underParable c → prohibited c) :
    prohibited caseInPoint := broadReading caseInPoint comparison

/-- II-II.64.2, arg. 2. The objection invokes Ezekiel 18 on conversion and life, then transfers the orientation toward repentance to human justice. -/
theorem the_ezekiel_objection_takes_opportunity_for_repentance_as_the_norm_for_the_human_judgment_it_compares_to_divine_justice
    {C : Type}
    (divineModelFavorsRepentance humanJudgmentShouldAllowTime : C → Prop)
    (caseInPoint : C)
    (ezekiel : divineModelFavorsRepentance caseInPoint)
    (imitation : ∀ c, divineModelFavorsRepentance c → humanJudgmentShouldAllowTime c) :
    humanJudgmentShouldAllowTime caseInPoint := imitation caseInPoint ezekiel

/-- II-II.64.2, arg. 3. The objection invokes Augustine on lying, Aristotle’s Ethics and charity’s wish for the friend’s life. Its argument depends on the prior intrinsic classification of the act. -/
theorem a_good_end_cannot_justify_an_act_already_classified_as_intrinsically_wrong_under_the_objectors_premise
    {A : Type}
    (intrinsicallyWrong goodEnd excusedByEnd : A → Prop)
    (deed : A)
    (classification : intrinsicallyWrong deed)
    (intendedGood : goodEnd deed)
    (limit : ∀ a, intrinsicallyWrong a → ¬ excusedByEnd a) :
    goodEnd deed ∧ ¬ excusedByEnd deed := ⟨intendedGood, limit deed classification⟩

/-- II-II.64.2, s. c.. Aquinas invokes Exodus 22 and a Psalm against the blanket prohibition advanced in the objections. The argument concerns the content of these historical texts and leaves the question of current authority open. -/
theorem the_exodus_citation_blocks_a_claim_that_every_old_law_penal_case_was_textually_prohibited
    {R : Type}
    (citedInOldLaw textuallyPrescribed textuallyProhibited : R → Prop)
    (citedPrecept : R)
    (exodus : citedInOldLaw citedPrecept ∧ textuallyPrescribed citedPrecept)
    (opposition : ∀ r, textuallyProhibited r → ¬ textuallyPrescribed r) :
    ¬ (∀ r, citedInOldLaw r → textuallyProhibited r) := fun h => opposition citedPrecept (h citedPrecept exodus.1) exodus.2

/-- II-II.64.2, ad 1. Aquinas follows Augustine in reading Matthew 13 as protective of the innocent. The earlier part–whole analysis applies where a proposal would harm the very good invoked for it. -/
theorem the_protection_of_the_wheat_limits_the_appeal_to_the_community_in_the_parable_of_the_weeds
    {C : Type}
    (concernsMember harmsCommonGood preservesCommonGood fitsAnalogy : C → Prop)
    (countercase : C)
    (membership : concernsMember countercase)
    (loss : harmsCommonGood countercase)
    (opposition : ∀ c, harmsCommonGood c → ¬ preservesCommonGood c)
    (commonEnd : ∀ c, fitsAnalogy c → preservesCommonGood c) :
    concernsMember countercase ∧ ¬ fitsAnalogy countercase := Aquinas.JusticeAndLife.a_part_whole_analogy_needs_a_further_premise_about_the_good_of_the_community concernsMember harmsCommonGood preservesCommonGood fitsAnalogy countercase membership loss opposition commonEnd

/-- II-II.64.2, ad 2. The reply maintains Ezekiel’s reference to repentance in cases Aquinas distinguishes from his historical account of serious public injury. The result records the protective branch of that distinction. -/
theorem the_opportunity_for_repentance_is_preserved_in_the_class_of_cases_aquinas_distinguishes_in_his_reply_to_ezekiel
    {C : Type}
    (repentantOpportunity sparedForRepentance : C → Prop)
    (caseInPoint : C)
    (ground : repentantOpportunity caseInPoint)
    (reply : ∀ c, repentantOpportunity c → sparedForRepentance c) :
    sparedForRepentance caseInPoint := reply caseInPoint ground

/-- II-II.64.2, ad 3. Aquinas uses a disputed analogy of forfeited rational dignity in his historical penal theory. The next article expressly says sinners and the just do not differ in nature. This theorem limits the inference from his analogy to an identity of kinds. -/
theorem an_analogical_reference_to_beasts_does_not_change_a_persons_natural_kind
    {B K : Type}
    (kind : B → K)
    (comparedByConduct : B → B → Prop)
    (person animal : B)
    (analogy : comparedByConduct person animal)
    (distinctKinds : kind person ≠ kind animal) :
    comparedByConduct person animal ∧ person ≠ animal := ⟨analogy, fun h => distinctKinds (congrArg kind h)⟩

end Aquinas.ProvidenceLifeAndTheScopeOfPenalAnalogiesDisputed
