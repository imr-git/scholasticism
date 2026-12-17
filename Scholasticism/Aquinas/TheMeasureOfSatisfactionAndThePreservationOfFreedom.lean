import Scholasticism.Aquinas.StagesAndLossOfCharityDisputed
import Scholasticism.Aquinas.RemissionContritionAndTheScopeOfDailyFault

namespace Aquinas.TheMeasureOfSatisfactionAndThePreservationOfFreedom

/-- III.79.5, arg. 1. The objection compares two applications of Christ’s sufficient satisfaction and transfers the complete remission assigned to baptism across their different modes of institution. -/
theorem baptisms_complete_remission_would_extend_to_eucharistic_reception_if_the_common_passion_fixed_the_same_direct_end_for_both
    {R : Type}
    (baptism meal : R)
    (fromPassion remitsAll : R → Prop)
    (origins : fromPassion baptism ∧ fromPassion meal)
    (baptismal : remitsAll baptism)
    (sameResult : ∀ x y, fromPassion x → fromPassion y → remitsAll x → remitsAll y) :
    remitsAll meal := sameResult _ _ origins.1 origins.2 baptismal

/-- III.79.5, ad 1. The reply assigns direct remission to baptism under the form of sharing Christ’s death and a direct end of nourishment to the Eucharist. The inference from common origin therefore needs an additional condition. -/
theorem dying_with_christ_and_being_nourished_in_christ_can_ground_different_direct_ends_for_two_rites_with_one_source
    {R S E : Type}
    (baptism meal : R)
    (source : R → S)
    (primaryEnd : R → E)
    (onePassion : source baptism = source meal)
    (ends : primaryEnd baptism ≠ primaryEnd meal) :
    ¬ (∀ x y, source x = source y → primaryEnd x = primaryEnd y) := fun h => ends (h _ _ onePassion)

/-- III.79.5, arg. 2. The objection combines the saying transmitted under Alexander with Leviticus 4 and 5. The gap is between some satisfactory effect and complete remission of every punishment. -/
theorem the_preeminence_of_the_eucharistic_offering_entails_complete_remission_only_if_an_earlier_offering_already_establishes_the_requisite_bound
    {O : Type}
    (earlier eucharist : O)
    (atLeastAsGreat : O → O → Prop)
    (fullySatisfies : O → Prop)
    (rank : atLeastAsGreat eucharist earlier)
    (older : fullySatisfies earlier)
    (transfer : ∀ a b, atLeastAsGreat a b → fullySatisfies b → fullySatisfies a) :
    fullySatisfies eucharist := transfer _ _ rank older

/-- III.79.5, ad 2. Aquinas denies both full worth of the ancient offerings in themselves and an invariably adequate disposition of the offerer. The text’s assertion of forgiveness does not equate these two measures. -/
theorem partial_satisfaction_in_the_older_offerings_does_not_establish_the_unqualified_premise_used_in_the_greater_offering_argument
    {O : Type}
    (earlier : O)
    (someRelief intrinsicTotal appliedTotal : O → Prop)
    (law : someRelief earlier)
    (limits : ¬ intrinsicTotal earlier ∧ ¬ appliedTotal earlier) :
    someRelief earlier ∧ ¬ (∀ caseOfOffering, someRelief caseOfOffering → intrinsicTotal caseOfOffering ∧ appliedTotal caseOfOffering) := ⟨law,fun h => limits.1 ((h _ law).1)⟩

/-- III.79.5, arg. 3. The objector reasons that the cause suffices for each part and that one part is remitted. The conclusion needs actual application to each part. -/
theorem passing_from_one_part_of_a_debt_to_every_part_needs_uniform_application_as_well_as_infinite_intrinsic_worth
    {P : Type}
    (firstPart : P)
    (canCover applied remitted : P → Prop)
    (partRemitted : remitted firstPart)
    (worth : ∀ p, canCover p)
    (uniformity : ∀ p, remitted firstPart → applied p)
    (effect : ∀ p, canCover p → applied p → remitted p) :
    ∀ p, remitted p := fun p => effect p (worth p) (uniformity p partRemitted)

/-- III.79.5, ad 3. The reply explicitly locates the limit in human devotion. The finite numerical model records the difference between two comparisons and makes no claim to measure grace or punishment numerically. -/
theorem the_part_of_a_debt_actually_appropriated_can_fall_short_of_the_debt_despite_sufficient_intrinsic_worth
    (worth debt applied : Nat)
    (adequacy : debt ≤ worth)
    (limitation : applied < debt) :
    debt ≤ worth ∧ applied ≠ debt := Aquinas.Tertia.an_offering_of_sufficient_worth_need_not_cancel_an_entire_debt_in_each_recipient worth debt applied adequacy limitation

/-- III.79.5, s. c.. The counterargument appeals to the continuing assignment of some satisfaction. It requires the premise that a warranted assignment presupposes a remaining debt. -/
theorem an_authorized_further_satisfaction_would_be_superfluous_if_every_previous_reception_had_cleared_the_whole_debt
    {P : Type}
    (person : P)
    (receives furtherSatisfaction cleared : P → Prop)
    (communion : receives person)
    (imposed : furtherSatisfaction person)
    (warrant : ∀ p, furtherSatisfaction p → ¬ cleared p) :
    ¬ (∀ p, receives p → cleared p) := fun h => warrant _ imposed (h _ communion)

/-- III.79.5, co.. Luke 21 supplies a reversal of outward and personal comparisons. Aquinas uses it to explain why devotion affects satisfaction. The scriptural example does not independently quantify what debt is remitted. -/
theorem the_widows_two_coins_show_that_a_lesser_visible_amount_need_not_mark_a_lesser_offering_in_the_comparison_that_christ_makes
    {P : Type}
    (widow rich : P)
    (lessMaterial countsForMore : P → P → Prop)
    (smallGift : lessMaterial widow rich)
    (verdict : countsForMore widow rich) :
    ¬ (∀ x y, lessMaterial x y → ¬ countsForMore x y) := fun h => h _ _ smallGift verdict

/-- III.79.6, arg. 1. The objection gives worthy recipients who later fall. This refutes a stronger universal guarantee beyond the strengthening Aquinas maintains. -/
theorem a_later_fall_refutes_a_preservative_meaning_only_if_preservation_guarantees_permanent_impeccability
    {P : Type}
    (person : P)
    (worthy laterFalls preventiveHelp : P → Prop)
    (caseGiven : worthy person ∧ laterFalls person)
    (guarantee : ∀ p, preventiveHelp p → ¬ laterFalls p) :
    ¬ (∀ p, worthy p → preventiveHelp p) := fun h => guarantee _ (h _ caseGiven.1) caseGiven.2

/-- III.79.6, ad 1. Aquinas qualifies the effect by the condition of the recipient. The earlier article’s conclusion models assistance and the continuing ability to choose otherwise. -/
theorem receiving_a_real_defense_against_sin_and_retaining_the_wayfarers_ability_to_sin_can_coexist
    {P : Type}
    (person : P)
    (strengthened receivesAid canFall : P → Prop)
    (strength : strengthened person)
    (aid : ∀ p, strengthened p → receivesAid p)
    (freeChoice : canFall person) :
    receivesAid person ∧ canFall person := Aquinas.Tertia.spiritual_strength_can_protect_against_future_sin_without_implying_impeccability P person strengthened receivesAid canFall strength aid freeChoice

/-- III.79.6, arg. 2. The objection transfers the possibility that charity will be lost to the alleged absence of preservative power in the sacrament of charity. -/
theorem the_possibility_of_losing_charity_would_exclude_its_preservative_role_if_every_preservative_cause_were_irrevocable
    {G : Type}
    (charity : G)
    (canBeLost preservative : G → Prop)
    (mutableRecipient : canBeLost charity)
    (permanency : ∀ g, preservative g → ¬ canBeLost g) :
    ¬ preservative charity := fun h => permanency _ h mutableRecipient

/-- III.79.6, ad 2. Aquinas appeals to Romans 13 on love doing no evil and then to freedom’s mutability. The II–II.24.11 reply distinguishes a later cessation from an intention to cease at the outset. -/
theorem a_later_loss_from_mutable_choice_does_not_retroactively_make_departure_the_aim_of_the_earlier_charity
    {P : Type}
    (person : P)
    (intendsGood laterDeparts intendsDeparture : P → Prop)
    (charitable : intendsGood person)
    (opposition : ∀ p, intendsGood p → ¬ intendsDeparture p)
    (change : laterDeparts person) :
    ¬ (∀ p, laterDeparts p → intendsDeparture p) := Aquinas.StagesAndLossOfCharityDisputed.a_later_failure_can_contradict_an_original_intention_without_being_part_of_that_original_intention intendsGood laterDeparts intendsDeparture person charitable opposition change

/-- III.79.6, arg. 3. The objector distinguishes the baptismal mitigation of the fomes. It treats such mitigation as the only way to protect against sin. -/
theorem excluding_direct_reduction_of_the_inclination_to_sin_would_rule_out_protection_only_if_all_protection_required_that_direct_effect
    {R : Type}
    (meal : R)
    (directlyReduces protects : R → Prop)
    (distinction : ¬ directlyReduces meal)
    (monopoly : ∀ r, protects r → directlyReduces r) :
    ¬ protects meal := fun h => distinction (monopoly _ h)

/-- III.79.6, ad 3. Aquinas gives an indirect causal chain through increased charity and a direct confirmation of the heart. Augustine’s account of the nourishment of charity provides the comparison underlying this application. -/
theorem growth_of_charity_can_indirectly_diminish_cupidity_even_when_the_direct_effect_is_strengthening_in_the_good
    {R : Type}
    (meal : R)
    (growsCharity strengthens lessensCupidity : R → Prop)
    (increase : growsCharity meal)
    (direct : strengthens meal)
    (consequence : ∀ r, growsCharity r → lessensCupidity r) :
    strengthens meal ∧ lessensCupidity meal := ⟨direct,consequence _ increase⟩

/-- III.79.6, s. c.. The counterauthority distinguishes two senses of death in John 6. Its argument requires the two interpretations to exhaust the intended senses here. -/
theorem the_promise_of_not_dying_can_be_read_as_protection_from_spiritual_death_when_a_bodily_guarantee_is_excluded
    (bodilyGuarantee spiritualPromise : Prop)
    (reading : bodilyGuarantee ∨ spiritualPromise)
    (bodilyDeath : ¬ bodilyGuarantee) :
    spiritualPromise := reading.resolve_left bodilyDeath

/-- III.79.6, co.. The analogy of food and medicine concerns inward strength, and the sign of the Passion concerns external opposition. Aquinas considers both within the same vulnerable life. -/
theorem inward_strength_and_an_outward_defense_are_two_ways_of_preserving_a_life_still_vulnerable_to_harm
    {P : Type}
    (person : P)
    (unitedToChrist markedByPassion inwardStrength externalDefense : P → Prop)
    (union : unitedToChrist person)
    (sign : markedByPassion person)
    (nourishment : ∀ p, unitedToChrist p → inwardStrength p)
    (victory : ∀ p, markedByPassion p → externalDefense p) :
    inwardStrength person ∧ externalDefense person := ⟨nourishment _ union,victory _ sign⟩

end Aquinas.TheMeasureOfSatisfactionAndThePreservationOfFreedom
