import Scholasticism.Lombard.CaptivityAndAgentsOfRedemptionArguments
import Scholasticism.Lombard.TwoWillsAndMeritArguments
import Scholasticism.Aquinas.AngelicEnd
import Scholasticism.Aquinas.TertiaPassion
import Scholasticism.Aquinas.WitnessesToGloryAndTheTwoVoices

namespace Aquinas.NecessityUnderAnEndAndFreedomToChooseMeans

/-- III.46.1, arg. 1. The objection cites Isaiah 45 on the unique Savior. If the necessity assigned to that savior implies lack of power, omnipotence excludes it. The reply identifies this reading as coercive. -/
theorem a_necessity_incompatible_with_omnipotence_is_excluded_for_the_divine_savior
    {P : Type}
    (savior : P)
    (omnipotent externallyNecessitated : P → Prop)
    (isaiah : omnipotent savior)
    (limitation : ∀ p, externallyNecessitated p → ¬ omnipotent p) :
    ¬ externallyNecessitated savior := fun need => limitation _ need isaiah

/-- III.46.1, ad 1. Aquinas limits the first objection to coercion on God’s side. The article’s distinction proves fulfillment under the ordinance without universal necessity. Adding freedom from compulsion leaves that result intact. -/
theorem the_exclusion_of_divine_coercion_leaves_open_a_necessity_relative_to_a_freely_fixed_ordinance
    {W : Type}
    (actual alternative : W)
    (ordained passion coercesGod : W → Prop)
    (choice : ordained actual)
    (fidelity : ∀ w, ordained w → passion w)
    (other : ¬ passion alternative)
    (willing : ¬ coercesGod actual) :
    (passion actual ∧ ¬ (∀ w, passion w)) ∧ ¬ coercesGod actual := ⟨Aquinas.Tertia.necessity_under_an_ordinance_does_not_establish_absolute_necessity W actual alternative ordained passion choice fidelity other,willing⟩

/-- III.46.1, arg. 2. The second objection construes Isaiah 53:7 in the received Latin as a willing offering. The particular notion of necessity it can exclude is one incompatible with voluntary action. -/
theorem isaiahs_willing_offering_excludes_necessity_in_the_sense_opposed_to_voluntariness
    {E : Type}
    (passion : E)
    (willing compelled : E → Prop)
    (isaiah : willing passion)
    (coercion : ∀ e, compelled e → ¬ willing e) :
    ¬ compelled passion := fun forced => coercion _ forced isaiah

/-- III.46.1, ad 2. Aquinas assigns the second objection to coercion on the side of Christ as man. Given that the chosen means is necessary for an end within this order, its willing acceptance supplies a counterexample to identifying that necessity with coercion. -/
theorem the_requirement_of_a_means_for_a_chosen_end_does_not_establish_coercion_of_christs_human_will
    {E : Type}
    (passion : E)
    (requiredForEnd voluntarilyChosen coerced : E → Prop)
    (endRule : requiredForEnd passion)
    (offering : voluntarilyChosen passion)
    (liberty : ∀ e, voluntarilyChosen e → ¬ coerced e) :
    (requiredForEnd passion ∧ ¬ coerced passion) ∧ ¬ (∀ e, requiredForEnd e → coerced e) := by
  have free := liberty passion offering
  exact ⟨⟨endRule,free⟩,fun all => free (all passion endRule)⟩

/-- III.46.1, arg. 3. The objection contrasts gratuitous release with the penalty deserved. A requirement of full satisfaction that the debtor alone must supply would block release under that arrangement. The restrictive premise is tested by the reply. -/
theorem unassisted_inability_to_pay_and_the_possibility_of_pardon_leave_the_combination_of_justice_and_gift_open
    {P : Type}
    (debtor : P)
    (paysAlone releasedByJustice : P → Prop)
    (insolvent : ¬ paysAlone debtor)
    (restriction : ∀ p, releasedByJustice p → paysAlone p) :
    ¬ releasedByJustice debtor := fun freed => insolvent (restriction _ freed)

/-- III.46.1, ad 3. The reply explains mercy through the giver providing the Son for satisfaction and justice through satisfaction made. Romans 3 and Ephesians 2 underlie the two aspects. The argument separates the gift of the means from satisfying the debt by the debtor alone. -/
theorem providing_the_satisfaction_a_debtor_cannot_supply_can_join_mercy_to_justice_in_one_release
    {P : Type}
    (debtor : P)
    (giftProvided debtSatisfied released paysAlone : P → Prop)
    (gift : giftProvided debtor)
    (appointed : ∀ p, giftProvided p → debtSatisfied p)
    (justice : ∀ p, debtSatisfied p → released p)
    (unable : ¬ paysAlone debtor) :
    (giftProvided debtor ∧ debtSatisfied debtor ∧ released debtor) ∧ ¬ (∀ p, released p → paysAlone p) := by
  have paid := appointed debtor gift
  have free := justice debtor paid
  exact ⟨⟨gift,paid,free⟩,fun all => unable (all debtor free)⟩

/-- III.46.1, arg. 4. The objector argues from the greater rank of angelic nature and the absence of its repair by the Passion. A universal rule by which the higher would have to receive every remedy of the lower is required. -/
theorem the_absence_of_a_passion_for_fallen_angels_extends_to_humans_only_if_rank_determines_the_same_remedy
    {N : Type}
    (angel human : N)
    (higher : N → N → Prop)
    (restoredByPassion : N → Prop)
    (rank : higher angel human)
    (absent : ¬ restoredByPassion angel)
    (comparison : ∀ a h, higher a h → restoredByPassion h → restoredByPassion a) :
    ¬ restoredByPassion human := fun h => absent (comparison _ _ rank h)

/-- III.46.1, ad 4. The reply points back to the Prima Pars. I.64.2 carries the bad end chosen by a fallen angel into the later occasion under its premise of fixity. If restoration requires abandoning that end then the comparison of remedies cannot be inferred from rank. -/
theorem the_fixity_of_the_fallen_angels_choice_changes_the_condition_of_possible_repair
    {P T : Type}
    (angel : P)
    (first later : T)
    (badEnd restored : P → T → Prop)
    (follows : T → T → Prop)
    (choice : badEnd angel first)
    (chronology : follows first later)
    (fixed : ∀ p t u, badEnd p t → follows t u → badEnd p u)
    (repair : ∀ p t, restored p t → ¬ badEnd p t) :
    badEnd angel later ∧ ¬ restored angel later := by
  have history := Aquinas.Prima.a_fixed_angelic_choice_and_later_obstinacy P T angel first later badEnd follows choice chronology fixed
  exact ⟨history.2,fun h => repair angel later h history.2⟩

/-- III.46.1, s. c.. John 3:14–15 compares the raising of the serpent with the lifting of the Son and states the end of life for the believer. Taking the latter as referring to the cross yields necessity on the supposition of the announced order. -/
theorem the_lifted_serpent_and_the_lifted_son_supply_a_typological_means_relative_to_an_end
    {E : Type}
    (life cross : E)
    (required : E → E → Prop)
    (announced : E → Prop)
    (john : announced life ∧ required life cross) :
    ∃ e, announced e ∧ required e cross := ⟨life,john⟩

/-- III.46.2, arg. 1. The objection reads the grain that remains alone unless it dies as Christ himself, following Augustine. The image makes fruit conditional on death within this account, before the further question whether all possible orders must share it. -/
theorem johns_grain_image_makes_the_death_a_condition_of_the_announced_fruit
    {W : Type}
    (actual : W)
    (dies bearsFruit : W → Prop)
    (saying : ∀ w, ¬ dies w → ¬ bearsFruit w)
    (harvest : bearsFruit actual) :
    ¬ ¬ dies actual := fun absent => saying _ absent harvest

/-- III.46.2, ad 1. The reply expressly qualifies the grain saying by divine foreknowledge and preordination. A different possible way need not preserve the fixed decree specifying this one. The earlier article formalization is applied to the distinction. -/
theorem the_fruit_announced_in_john_is_conditioned_on_the_passage_to_death_in_the_order_foreknown
    {W : Type}
    (other : W)
    (possible otherWay sameDecree passion : W → Prop)
    (power : possible other)
    (different : otherWay other)
    (alternative : ∀ w, otherWay w → ¬ passion w)
    (fixed : ∀ w, sameDecree w → passion w) :
    (possible other ∧ ¬ sameDecree other) ∧ ¬ (∀ w, possible w → sameDecree w) := by
  have distinction := Aquinas.Tertia.alternative_deliverance_is_consistent_with_power_but_not_with_the_same_fixed_decree W other possible otherWay sameDecree passion power different alternative fixed
  exact ⟨distinction,fun all => distinction.2 (all other power)⟩

/-- III.46.2, arg. 2. Hilary is invoked for a conditional between deliverance and the Passion. The Master also uses a conditional form when interpreting a prayer about the disciples’ release. Here the objection takes the object of prayer more broadly. A conditional about fulfillment need not exclude every other possible ordinance. -/
theorem the_cup_prayer_gives_a_conditional_connection_between_its_requested_end_and_drinking_the_cup
    (petition deliverance cup : Prop)
    (request : petition → deliverance)
    (condition : deliverance → cup) :
    (petition → cup) ∧ ¬ (deliverance ∧ ¬ cup) := Lombard.hilarys_reading_of_the_cup_requires_the_passion_as_a_condition_of_the_disciples_release petition deliverance cup request condition

/-- III.46.2, ad 2. Aquinas reads the conditional clause with the prayer that the Father’s will be done. Among histories satisfying the specified disposition, passage of the cup without the Passion is excluded. The statement does not quantify over histories outside that restriction. -/
theorem the_prayer_conforms_to_the_fathers_disposition_while_leaving_the_question_of_absolute_possibility_distinct
    {W : Type}
    (ordained passesWithoutDrinking : W → Prop)
    (will : ∀ w, ordained w → ¬ passesWithoutDrinking w) :
    ¬ (∃ w, ordained w ∧ passesWithoutDrinking w) := fun ⟨w,order,escape⟩ => will w order escape

/-- III.46.2, arg. 3. The objection appeals to divine fidelity in 2 Timothy and takes the demand of satisfaction through the Passion as universally required by justice. With this premise no just order could omit it. -/
theorem a_demand_of_divine_justice_would_exclude_other_ways_if_it_were_unconditional
    {W : Type}
    (other : W)
    (just satisfaction : W → Prop)
    (justice : just other)
    (necessity : ∀ w, just w → satisfaction w) :
    satisfaction other := necessity _ justice

/-- III.46.2, ad 3. The reply distinguishes a judge charged with the rights of a third party from a creditor forgiving an offense committed against himself. Aquinas applies the second condition to God as supreme good. A possible remission without satisfaction then defeats the objection’s universal rule. -/
theorem an_offense_against_the_one_who_waives_his_claim_does_not_impose_the_same_duties_as_a_judges_debt_to_another
    {E : Type}
    (waiver : E)
    (ownClaim thirdPartyWrong wrongInWaiving requiresPayment : E → Prop)
    (offense : ownClaim waiver ∧ ¬ thirdPartyWrong waiver)
    (jurisdiction : ∀ e, ownClaim e → ¬ thirdPartyWrong e → ¬ wrongInWaiving e)
    (remits : ¬ requiresPayment waiver) :
    (¬ wrongInWaiving waiver ∧ ¬ requiresPayment waiver) ∧ ¬ (∀ e, ¬ requiresPayment e → wrongInWaiving e) := by
  have lawful := jurisdiction waiver offense.1 offense.2
  exact ⟨⟨lawful,remits⟩,fun all => lawful (all waiver remits)⟩

/-- III.46.2, arg. 4. The objection takes the Fathers’ belief and the axiom that a false object cannot belong to faith. These yield the truth of the prediction. Their extension to a denial of every alternate divine order is what the reply challenges. -/
theorem the_ancient_fathers_belief_and_the_truth_of_faith_exclude_actual_falsity_of_the_predicted_passion
    {C : Type}
    (passion : C)
    (believed trueOf : C → Prop)
    (fathers : believed passion)
    (veracity : ∀ c, believed c → trueOf c) :
    trueOf passion := veracity _ fathers

/-- III.46.2, ad 4. The reply grounds the truth of faith and Scripture in foreknowledge and divine ordering. A model in which the proposition reliably holds wherever foreknown, with an alternative not sharing that foreknowledge, distinguishes actuality and absolute necessity. -/
theorem infallible_faith_about_the_decree_in_the_actual_order_does_not_assert_that_the_same_decree_is_absolutely_necessary
    {W : Type}
    (actual other : W)
    (foreknown passion : W → Prop)
    (actualKnowledge : foreknown actual)
    (fidelity : ∀ w, foreknown w → passion w)
    (alternative : ¬ passion other) :
    (passion actual ∧ ¬ foreknown other) ∧ ¬ (∀ w, passion w) := ⟨⟨fidelity _ actualKnowledge,fun h => alternative (fidelity _ h)⟩,fun all => alternative (all other)⟩

/-- III.46.2, s. c.. Both the Master in III.20 and Aquinas here cite Augustine, On the Trinity XIII, on deliverance by another possible way. From the Master’s distinction there is a distinct means no better in the stated order of fitness, and the chosen one can at the same time manifest love. The scale represents a comparison, not measured theology. -/
theorem augustines_assertion_of_another_possible_means_is_compatible_with_the_fittingness_of_the_way_chosen
    {M : Type}
    (chosen other : M)
    (canFree showsLove : M → Prop)
    (fitness : M → Nat)
    (actual : canFree chosen)
    (possible : canFree other)
    (distinct : chosen ≠ other)
    (love : showsLove chosen)
    (comparison : ∀ m, canFree m → fitness m ≤ fitness chosen) :
    (showsLove chosen ∧ canFree chosen) ∧ (∃ m, canFree m ∧ m ≠ chosen ∧ fitness m ≤ fitness chosen) := by
  have augustine := Lombard.another_possible_means_of_liberation_is_compatible_with_the_special_fittingness_of_the_chosen_means chosen other canFree showsLove fitness actual possible distinct love comparison
  exact ⟨augustine.1,augustine.2.1⟩

end Aquinas.NecessityUnderAnEndAndFreedomToChooseMeans
