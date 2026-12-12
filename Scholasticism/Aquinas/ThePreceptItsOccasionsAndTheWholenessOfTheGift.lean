import Scholasticism.Aquinas.EvidenceOfDevotionAndTheFrequencyOfReception

namespace Aquinas.ThePreceptItsOccasionsAndTheWholenessOfTheGift

/-- III.80.11, arg. 1. The objector argues from the centurion’s praised refusal to receive Christ at home and the absence of a reported visit. Extending the example requires a transfer to a standing command. -/
theorem praising_the_centurions_humility_yields_permission_for_permanent_abstention_only_if_his_case_supplies_a_rule_for_every_occasion
    {D : Type}
    (visit : D)
    (abstains permitted : D → Prop)
    (exampleGiven : abstains visit ∧ permitted visit)
    (generalization : ∀ a b, abstains a → permitted a → permitted b) :
    ∀ b, permitted b := fun d => generalization visit d exampleGiven.1 exampleGiven.2

/-- III.80.11, ad 1. Gregory’s rule on humility excludes obstinate refusal of a beneficial command. Aquinas observes that Christ did not command the centurion to receive him at home. -/
theorem the_centurions_case_lacks_the_command_present_in_the_case_of_permanent_refusal_of_communion
    {A : Type}
    (visit reception : A)
    (commanded refusalHumble : A → Prop)
    (centurion : ¬ commanded visit)
    (institution : commanded reception)
    (gregory : ∀ a, commanded a → ¬ refusalHumble a) :
    ¬ refusalHumble reception ∧ visit ≠ reception := ⟨gregory _ institution,fun h => centurion (h.symm ▸ institution)⟩

/-- III.80.11, arg. 2. The objection cites the earlier discussion of necessity for salvation. It transfers nonnecessity to permission to omit the sign throughout a person’s life. -/
theorem an_argument_from_nonnecessity_to_permanent_abstention_needs_to_cover_the_person_and_every_relevant_sense_of_necessity
    {P : Type}
    (person : P)
    (necessary mayAlwaysOmit : P → Prop)
    (nonnecessity : ¬ necessary person)
    (transfer : ∀ p, ¬ necessary p → mayAlwaysOmit p) :
    mayAlwaysOmit person := transfer _ nonnecessity

/-- III.80.11, ad 2. The reply distinguishes the child case from the case of adults. The relevant necessity claim must be indexed to its subject. -/
theorem nonnecessity_of_oral_reception_in_the_baptized_child_does_not_remove_the_adults_obligation_when_the_occasion_is_given
    {P : Type}
    (child adult : P)
    (outwardRequired : P → Prop)
    (childCase : ¬ outwardRequired child)
    (adultCase : outwardRequired adult) :
    (∃ p, ¬ outwardRequired p) ∧ ¬ (∀ p, ¬ outwardRequired p) ∧ adult ≠ child := ⟨⟨child,childCase⟩,fun h => h _ adultCase,fun h => childCase (h ▸ adultCase)⟩

/-- III.80.11, arg. 3. The objection compares those impeded by serious fault and those under the ordinary obligation. The proposed advantage requires treating present exclusion as a release. -/
theorem a_present_impediment_would_place_the_sinner_in_a_preferable_position_only_if_exclusion_counted_as_an_advantage_and_released_the_obligation
    {P : Type}
    (impededPerson : P)
    (impeded excused advantaged : P → Prop)
    (fault : impeded impededPerson)
    (exemption : ∀ p, impeded p → excused p)
    (gain : ∀ p, excused p → advantaged p) :
    advantaged impededPerson := gain _ (exemption _ fault)

/-- III.80.11, ad 3. Aquinas distinguishes loss of a good through continued fault from a penitent whose temporary delay follows counsel. The bare fact of omitting the meal does not settle accountability. -/
theorem temporary_abstention_under_penitential_counsel_and_persistent_fault_can_receive_different_verdicts_despite_the_same_outward_omission
    {P : Type}
    (penitent persistent : P)
    (omits followsCounsel unreformed excused : P → Prop)
    (absence : omits penitent ∧ omits persistent)
    (direction : followsCounsel penitent)
    (fault : unreformed persistent)
    (leave : ∀ p, followsCounsel p → excused p)
    (obligation : ∀ p, unreformed p → ¬ excused p) :
    (omits penitent ∧ excused penitent) ∧ (omits persistent ∧ ¬ excused persistent) ∧ ¬ (∀ p, omits p → excused p) := by
  have no := obligation _ fault
  exact ⟨⟨absence.1,leave _ direction⟩,⟨absence.2,no⟩,fun h => no (h _ absence.2)⟩

/-- III.80.11, s. c.. Aquinas introduces John 6, then distinguishes incorporation, desire and opportunity in the determination. The inference proves only the desire condition until an opportunity is added. -/
theorem johns_condition_for_life_reaches_a_necessary_desire_for_the_meal_through_the_spiritual_interpretation_of_eating
    {P : Type}
    (life participates desires : P → Prop)
    (john : ∀ p, life p → participates p)
    (reading : ∀ p, participates p → desires p) :
    ∀ p, life p → desires p := fun p h => reading p (john p h)

/-- III.80.11, co.. Aquinas connects the desire included in spiritual participation to its fulfillment when the opportunity exists. Christ’s command supplies the act, and the Church determines the times. -/
theorem a_divine_precept_and_an_ecclesiastically_appointed_occasion_can_jointly_bind_one_to_act_when_fulfillment_becomes_possible
    {P D : Type}
    (person : P)
    (appointed : D)
    (desires : P → Prop)
    (scheduled : D → Prop)
    (opportunity due : P → D → Prop)
    (participation : desires person)
    (statute : scheduled appointed)
    (occasion : ∀ p d, scheduled d → opportunity p d)
    (precept : ∀ p d, desires p → opportunity p d → due p d) :
    ∃ d, scheduled d ∧ opportunity person d ∧ due person d := ⟨appointed,statute,occasion _ _ statute,precept _ _ participation (occasion _ _ statute)⟩

/-- III.80.12, arg. 1. The objection treats the condemnation of partial reception as uniformly binding. The reply assigns the cited rule an office-specific scope. -/
theorem the_gelasian_ban_reaches_every_communicant_only_if_every_communicant_belongs_to_its_addressed_class
    {P : Type}
    (lay : P)
    (addressed mustReceiveBoth : P → Prop)
    (extensionRule : addressed lay)
    (canonical : ∀ p, addressed p → mustReceiveBoth p) :
    mustReceiveBoth lay := canonical _ extensionRule

/-- III.80.12, ad 1. Aquinas reads Gelasius as speaking about priests and cites Toledo on the sacrificing priest’s own participation. The rule is indexed to the person who consecrates at that offering. -/
theorem requiring_a_celebrant_to_receive_both_kinds_at_every_offering_does_not_of_itself_impose_the_same_duty_on_every_other_recipient
    {P E : Type}
    (priest lay : P)
    (offering : E)
    (consecrates boundAsCelebrant : P → E → Prop)
    (office : consecrates priest offering)
    (layStatus : ¬ consecrates lay offering)
    (norm : ∀ p e, boundAsCelebrant p e ↔ consecrates p e) :
    boundAsCelebrant priest offering ∧ ¬ boundAsCelebrant lay offering ∧ ¬ (∀ p, boundAsCelebrant p offering) := by
  have no : ¬ boundAsCelebrant lay offering := fun h => layStatus ((norm _ _).mp h)
  exact ⟨(norm _ _).mpr office,no,fun h => no (h lay)⟩

/-- III.80.12, arg. 2. The objection moves from the need for both kinds to complete the sacrament to a condition on the use of every communicant. -/
theorem the_objection_of_dividing_the_mystery_requires_making_the_rites_completeness_depend_on_each_participants_receiving_both
    {E P : Type}
    (celebration : E)
    (person : P)
    (complete : E → Prop)
    (receivesBoth : P → E → Prop)
    (oneKind : ¬ receivesBoth person celebration)
    (standard : ∀ e p, complete e → receivesBoth p e) :
    ¬ complete celebration := fun h => oneKind (standard _ _ h)

/-- III.80.12, ad 2. The reply locates perfection in consecrating the matter. The priest receives both. A lay use under one species does not undo that completion. -/
theorem a_celebration_completed_in_the_consecration_and_its_priestly_use_can_include_a_lay_person_receiving_only_one_kind
    {E P : Type}
    (celebration : E)
    (lay : P)
    (consecrated ministerUsedBoth complete : E → Prop)
    (receivesBoth : P → E → Prop)
    (matter : consecrated celebration)
    (priest : ministerUsedBoth celebration)
    (condition : ∀ e, consecrated e → ministerUsedBoth e → complete e)
    (layUse : ¬ receivesBoth lay celebration) :
    complete celebration ∧ ¬ (∀ e p, complete e → receivesBoth p e) := by
  have full := condition _ matter priest
  exact ⟨full,fun h => layUse (h _ _ full)⟩

/-- III.80.12, arg. 3. The objection points to blood both as an expression of the Passion and as offered for salvation. Its inference makes the more expressive kind individually indispensable. -/
theorem a_species_expressing_the_passion_more_clearly_would_be_required_of_each_communicant_only_if_expressive_priority_governed_each_persons_use
    {S : Type}
    (wine bread : S)
    (moreExpressive : S → S → Prop)
    (individuallyRequired : S → Prop)
    (passion : moreExpressive wine bread)
    (inference : ∀ a b, moreExpressive a b → individuallyRequired a) :
    individuallyRequired wine := inference _ _ passion

/-- III.80.12, ad 3. Aquinas appeals to the priest offering in the name of all and to the whole Christ under each species. The earlier argument about two signs and one personal gift establishes the latter distinction. -/
theorem the_whole_person_received_under_either_species_does_not_annul_the_distinction_between_the_two_signs_in_the_memorial_offering
    {S P : Type}
    (bread wine : S)
    (christ : P)
    (present : S → P)
    (difference : bread ≠ wine)
    (loaf : present bread = christ)
    (cup : present wine = christ) :
    (present bread = present wine) ∧ ¬ (∀ x y, present x = present y → x = y) := ⟨loaf.trans cup.symm,Aquinas.TheDirectGiftAndTheChangingRelationsOfBodyAndSoul.the_gloss_on_the_chalice_can_assert_one_recipient_gift_under_marks_that_remain_distinct bread wine christ present difference loaf cup⟩

/-- III.80.12, s. c.. The counterauthority invokes a liturgical custom. It first establishes what some churches do. Assessment of the custom’s legitimacy needs the reasons in the determination. -/
theorem the_attested_practice_of_some_churches_supplies_a_counterexample_to_a_claim_about_uniform_actual_distribution
    {C : Type}
    (church : C)
    (distributesBread distributesCup : C → Prop)
    (practice : distributesBread church ∧ ¬ distributesCup church) :
    ¬ (∀ c, distributesBread c → distributesCup c) := fun h => practice.2 (h _ practice.1)

/-- III.80.12, co.. The office of the celebrant and the precautions Aquinas attributes to local churches bear on distinct uses. The proof exhibits the distinction between the recipient’s whole gift and twofold representation. -/
theorem the_whole_gift_to_a_communicant_and_the_twofold_representation_in_the_celebration_have_different_conditions_of_completion
    {E : Type}
    (oneKind : E)
    (whole both fullSign : E → Prop)
    (concomitance : whole oneKind)
    (single : ¬ both oneKind)
    (representation : ∀ e, fullSign e → both e) :
    whole oneKind ∧ ¬ (∀ e, whole e → fullSign e) := by
  have distinction := Aquinas.Tertia.wholeness_under_one_species_and_the_completeness_of_a_celebration_are_different_conditions E oneKind whole both fullSign concomitance single representation
  exact ⟨distinction.1,fun h => distinction.2 (h _ distinction.1)⟩

end Aquinas.ThePreceptItsOccasionsAndTheWholenessOfTheGift
