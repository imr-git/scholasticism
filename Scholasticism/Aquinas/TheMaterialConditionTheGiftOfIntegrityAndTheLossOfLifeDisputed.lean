import Scholasticism.Aquinas.LossOfOriginalIntegrity
import Scholasticism.Aquinas.SecondaryAgents
import Scholasticism.Aquinas.Paradise
import Scholasticism.Aquinas.TheFirstFallTwoKindsOfGravityAndTheTwoObjectsOfDeceptionDisputed

namespace Aquinas.TheMaterialConditionTheGiftOfIntegrityAndTheLossOfLifeDisputed

/-- II-II.164.1, arg. 1. The objection cites composition out of contraries and the definition of the human as mortal. In the Prima Pars bodily susceptibility coexists with a conditional gift of preservation, under the explicit theological premises of the original state. -/
theorem the_natural_corruptibility_of_bodily_matter_does_not_exclude_a_preserving_gift
    {P : Type}
    (adam : P)
    (obedient endowed preserved corruptible : P → Prop)
    (order : obedient adam)
    (gift : endowed adam)
    (matter : corruptible adam)
    (protection : ∀ p, obedient p → endowed p → preserved p) :
    preserved adam ∧ corruptible adam := Aquinas.Prima.conditional_preservation_differs_from_intrinsic_indissolubility P adam obedient endowed preserved corruptible order gift matter protection

/-- II-II.164.1, arg. 2. The objection cites the common end of humans and other animals in Ecclesiastes 3. Two creatures can share the material condition while having different histories of an added protection. -/
theorem the_shared_mortality_in_ecclesiastes_does_not_establish_that_every_explanation_of_it_is_shared
    {P : Type}
    (mortal hadProtection : P → Prop)
    (human animal : P)
    (common : mortal human ∧ mortal animal)
    (different : hadProtection human ∧ ¬ hadProtection animal) :
    ¬ (∀ a b, mortal a → mortal b → (hadProtection a ↔ hadProtection b)) := fun h => different.2 ((h _ _ common.1 common.2).mp different.1)

/-- II-II.164.1, arg. 3. The objection distinguishes the first parents as individuals from human nature as shared. The consequence is general only given an account of how the loss of a common endowment is transmitted. -/
theorem a_personal_act_can_affect_descendants_if_a_shared_condition_depends_on_what_is_transmitted
    {P : Type}
    (descendant unaffected receivesGift : P → Prop)
    (dependency : ∀ p, unaffected p → receivesGift p)
    (transmission : ∀ p, descendant p → ¬ receivesGift p) :
    ∀ p, descendant p → ¬ unaffected p := fun p h kept => transmission p h (dependency p kept)

/-- II-II.164.1, arg. 4. The objector expects equal descent to imply equal timing and hardship. Two persons can have the same inherited condition but different durations, which contradicts that inference. -/
theorem common_descent_alone_implies_equal_timing_of_death_only_under_a_determinacy_assumption
    {P : Type}
    (inherited : P → Prop)
    (duration : P → Nat)
    (first second : P)
    (shared : inherited first ∧ inherited second)
    (variation : duration first ≠ duration second) :
    ¬ (∀ a b, inherited a → inherited b → duration a = duration b) := fun h => variation (h _ _ shared.1 shared.2)

/-- II-II.164.1, arg. 5. The objector treats Wisdom 1:13 as excluding every relation of death to God, including the order of just punishment. A denial regarding the defect itself does not by itself entail a denial regarding justice in response to a fault. -/
theorem wisdoms_denial_of_divine_authorship_excludes_a_penal_order_only_under_an_identification_of_the_two_aspects
    {A : Type}
    (sourceOfDefect ordersJustly : A → Prop)
    (caseOfLoss : A)
    (wisdom : ¬ sourceOfDefect caseOfLoss) :
    (∀ a, ordersJustly a → sourceOfDefect a) → ¬ ordersJustly caseOfLoss := fun h order => wisdom (h _ order)

/-- II-II.164.1, arg. 6. The objector appeals to the merit of martyrdom. The preceding treatment of martyrdom makes this excellence a sign of charity in the act of bearing the loss, which distinguishes the good act from the harm endured. -/
theorem the_martyrs_endurance_can_witness_charity_even_when_death_is_suffered_as_a_loss
    {A : Type}
    (enduresDeath expressesLove excellentAsSign : A → Prop)
    (testimony : A)
    (endurance : enduresDeath testimony)
    (love : expressesLove testimony)
    (sign : ∀ a, expressesLove a → excellentAsSign a) :
    ∃ a, enduresDeath a ∧ excellentAsSign a := Aquinas.MartyrdomAndWitness.the_value_of_martyrdom_as_a_sign_depends_on_the_charity_it_expresses enduresDeath expressesLove excellentAsSign testimony endurance love sign

/-- II-II.164.1, arg. 7. The objection considers the subject before and after bodily life has ceased. If an experienced pain requires sensation and the completed privation excludes sensation, that state has no experienced pain. A further premise would be needed to exclude every sense of punishment. -/
theorem the_absence_of_sensation_in_completed_death_excludes_pain_then_without_excluding_loss
    {S : Type}
    (living senses pain : S → Prop)
    (afterDeath : S)
    (deprivation : ¬ living afterDeath)
    (organ : ∀ s, senses s → living s)
    (feeling : ∀ s, pain s → senses s) :
    ¬ pain afterDeath := fun h => deprivation (organ _ (feeling _ h))

/-- II-II.164.1, arg. 8. The Genesis narrative includes a long subsequent life. One may lose an immunity now without the event from which it protected having already occurred. -/
theorem survival_after_the_breach_excludes_immediate_death_but_not_the_immediate_loss_of_protection
    {T : Type}
    (alive immune : T → Prop)
    (day : T)
    (survives : alive day)
    (protectionLost : ¬ immune day) :
    ¬ (∀ t, alive t → immune t) := fun h => protectionLost (h day survives)

/-- II-II.164.1, s. c.. Romans 5 supplies the theological link. On the account of original integrity, the bodily protection depends upon a gift lost in the Fall. The earlier body establishes the intervening loss under that dependency. -/
theorem pauls_connection_from_sin_to_death_can_be_read_through_the_loss_of_original_protection
    {P : Type}
    (retainsIntegrity bodilyProtection : P → Prop)
    (fallen : P)
    (rupture : ¬ retainsIntegrity fallen)
    (depends : ∀ p, bodilyProtection p → retainsIntegrity p) :
    ¬ bodilyProtection fallen := Aquinas.LossOfOriginalIntegrity.loss_of_a_preternatural_gift_can_explain_the_loss_of_its_effect_under_an_explicit_dependency retainsIntegrity bodilyProtection fallen rupture depends

/-- II-II.164.1, ad 1. Aquinas distinguishes consequences of chosen matter from the end for which it was selected. Iron supplies hardness and a susceptibility to rust. An artisan wishing to preserve the former while removing the latter need not intend both equally. -/
theorem an_iron_saws_suitability_for_cutting_does_not_make_its_susceptibility_to_rust_the_purpose_for_which_its_matter_was_chosen
    {F : Type}
    (propertyOfIron intendedForCutting : F → Prop)
    (hardness rustLiability : F)
    (material : propertyOfIron hardness ∧ propertyOfIron rustLiability)
    (endChosen : intendedForCutting hardness)
    (incidental : ¬ intendedForCutting rustLiability) :
    (∃ f, propertyOfIron f ∧ intendedForCutting f) ∧ ¬ (∀ f, propertyOfIron f → intendedForCutting f) := ⟨⟨hardness,material.1,endChosen⟩,fun h => incidental (h _ material.2)⟩

/-- II-II.164.1, ad 2. Aquinas restricts the comparison of Ecclesiastes to the bodily condition and distinguishes the human soul from that of other animals in his account of form. Equality with respect to one predicate cannot settle equality with respect to the other. -/
theorem an_agreement_as_to_material_corruptibility_leaves_open_a_difference_under_the_account_of_form
    {P : Type}
    (corruptibleBody incorruptibleForm : P → Prop)
    (human animal : P)
    (matter : corruptibleBody human ∧ corruptibleBody animal)
    (forms : incorruptibleForm human ∧ ¬ incorruptibleForm animal) :
    ∃ x y, corruptibleBody x ∧ corruptibleBody y ∧ (incorruptibleForm x ∧ ¬ incorruptibleForm y) := ⟨human,animal,matter.1,matter.2,forms⟩

/-- II-II.164.1, ad 3. The reply treats the initial endowment as one intended for descendants through their first parents. Its loss by the source of transmission rules out reception by that route. This is a theological understanding of shared nature. -/
theorem the_parents_role_as_principles_of_transmission_extends_loss_of_a_common_protection_to_descendants
    {P : Type}
    (descendant receives hasOriginalProtection : P → Prop)
    (sourceRetains : Prop)
    (giftGivenThroughSource : ∀ p, receives p → sourceRetains)
    (condition : ∀ p, descendant p → hasOriginalProtection p → receives p)
    (breach : ¬ sourceRetains) :
    ∀ p, descendant p → ¬ hasOriginalProtection p := fun p desc protection => breach (giftGivenThroughSource p (condition p desc protection))

/-- II-II.164.1, ad 4. Aquinas distinguishes the loss of integrity from contingent bodily consequences. Romans 9 and the prior denial of a separately existing soul rule out a soul’s supposed merits before this bodily life as its explanation in this account. The comparison of bodily outcomes has its own premise. -/
theorem unequal_later_outcomes_need_not_differ_in_the_initial_loss_or_be_explained_by_premortal_merit
    {P : Type}
    (soul : P)
    (beforeUnion naturallyComplete initiallyPerfect : P → Prop)
    (byPremortalMerit : P → Prop)
    (initial : initiallyPerfect soul)
    (natural : ∀ p, initiallyPerfect p → naturallyComplete p)
    (incomplete : ∀ p, beforeUnion p → ¬ naturallyComplete p)
    (priorLife : ∀ p, byPremortalMerit p → beforeUnion p) :
    ¬ byPremortalMerit soul := fun h => Aquinas.Prima.prior_disembodied_existence_conflicts_with_the_first_integrity_of_human_nature P soul beforeUnion naturallyComplete initiallyPerfect initial natural incomplete (priorLife soul h)

/-- II-II.164.1, ad 5. Aquinas takes Wisdom 1 under the description of loss proper to human nature. Augustine’s Retractations qualify the attribution to God by justice. The distinction of descriptions is necessary for the differently qualified predicates to coexist. -/
theorem the_defect_of_death_and_its_order_as_punishment_can_have_distinct_descriptions_in_wisdom_and_augustine
    {D : Type}
    (fromGod : D → Prop)
    (defect justOrder : D)
    (wisdom : ¬ fromGod defect)
    (justice : fromGod justOrder) :
    defect ≠ justOrder := fun e => wisdom (e.symm ▸ justice)

/-- II-II.164.1, ad 6. Augustine contrasts the unjust person’s bad use of a good law with the just person’s good use of death. The two cases contradict any biconditional that fixes the value of the use by the item’s value. -/
theorem the_goodness_of_using_a_thing_is_not_determined_by_whether_the_thing_used_is_a_good
    {A : Type}
    (goodThing goodUse : A → Prop)
    (law death : A)
    (misuse : goodThing law ∧ ¬ goodUse law)
    (endurance : ¬ goodThing death ∧ goodUse death) :
    (¬ (∀ a, goodThing a → goodUse a)) ∧ ¬ (∀ a, goodUse a → goodThing a) := ⟨fun h => misuse.2 (h law misuse.1),fun h => endurance.1 (h death endurance.2)⟩

/-- II-II.164.1, ad 7. Aquinas distinguishes the loss, the instant at which life ends, and the preceding process. The process can involve sensation although the subsequent privation excludes it. The penalty of loss is therefore distinguishable from that of sensation. -/
theorem the_process_of_dying_can_be_felt_before_the_completed_privation_in_which_sensation_has_ceased
    {S : Type}
    (undergoing completed feels : S → Prop)
    (process terminus : S)
    (approach : undergoing process ∧ feels process)
    (privation : completed terminus ∧ ¬ feels terminus) :
    ∃ a b, undergoing a ∧ completed b ∧ feels a ∧ ¬ feels b ∧ a ≠ b := ⟨process,terminus,approach.1,privation.1,approach.2,privation.2,fun e => privation.2 (e ▸ approach.2)⟩

theorem the_day_a_condition_of_mortality_begins_can_precede_the_day_bodily_life_ends (firstDay interval : Nat) (lifeContinues : 0 < interval) :
    firstDay < firstDay + interval := Nat.lt_add_of_pos_right lifeContinues

end Aquinas.TheMaterialConditionTheGiftOfIntegrityAndTheLossOfLifeDisputed
