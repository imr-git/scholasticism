import Scholasticism.Aquinas.JurisdictionAndCareDisputed
import Scholasticism.Aquinas.TheRecipientsIntentionFaithAndTheChurchsProfession

namespace Aquinas.ConsentParentalCareAndTheLimitsOfHumanMinistry

/-- III.68.10, arg. 1. The first objection repeats the comparison of temporal and eternal dangers from II–II.10.12. Its inference presupposes that ranking the danger transfers authority from one case to another. The proof makes the disputed premise explicit. -/
theorem the_transfer_from_the_gravity_of_a_danger_to_an_outsiders_authority_requires_a_separate_principle
    {D : Type}
    (spiritual temporal : D)
    (moreSerious : D → D → Prop)
    (authorized : D → Prop)
    (ranking : moreSerious spiritual temporal)
    (ordinary : authorized temporal)
    (transfer : ∀ d e, moreSerious d e → authorized e → authorized d) :
    authorized spiritual := Aquinas.JurisdictionAndCareDisputed.ranking_two_dangers_does_not_itself_establish_an_outsiders_right_to_intervene moreSerious authorized spiritual temporal ranking ordinary transfer

/-- III.68.10, ad 1. Aquinas applies the same reasoning developed in II–II.10.12: the good intended does not dissolve the conditions of rightful authority. Under his stated account of the parents’ duty, a proposed action can aim at a good and still be impermissible. -/
theorem the_intended_spiritual_benefit_does_not_by_itself_authorize_infringement_of_the_childs_relationship_of_care
    {A : Type}
    (actGiven : A)
    (seeksBenefit respectsCare permissible : A → Prop)
    (motive : seeksBenefit actGiven)
    (violation : ¬ respectsCare actGiven)
    (justice : ∀ a, permissible a → respectsCare a) :
    ∃ a, seeksBenefit a ∧ ¬ permissible a := Aquinas.JurisdictionAndCareDisputed.the_desire_to_protect_a_child_does_not_remove_the_condition_of_rightful_care seeksBenefit respectsCare permissible actGiven motive violation justice

/-- III.68.10, arg. 2. The objector relies on a medieval discriminatory assertion about the civil status of Jewish subjects and other unbelievers. Reconstructing the argument does not establish that assertion. Even taken as a premise, it requires an independent transfer from civil rule to unrestricted familial authority. -/
theorem the_asserted_civil_status_yields_an_unrestricted_authority_over_a_child_only_on_the_objections_assumption_about_its_scope
    {R : Type}
    (ruler : R)
    (civilClaim unlimitedCare : R → Prop)
    (historicalAllegation : civilClaim ruler)
    (extension : ∀ r, civilClaim r → unlimitedCare r) :
    unlimitedCare ruler := Aquinas.JurisdictionAndCareDisputed.a_claim_to_civil_rule_would_imply_unlimited_familial_authority_only_if_distinct_domains_were_collapsed civilClaim unlimitedCare ruler historicalAllegation extension

/-- III.68.10, ad 2. Aquinas limits the civil status alleged in the preceding objection by the order of natural and divine right. The earlier paired argument in II–II.10.12 supplies a ruler to whom the asserted civil relation and the limiting norm both apply. -/
theorem the_scope_of_civil_jurisdiction_does_not_displace_the_natural_rights_that_govern_parental_care
    {R : Type}
    (ruler : R)
    (civilAuthority mayOverride subjectToRight : R → Prop)
    (office : civilAuthority ruler)
    (limit : subjectToRight ruler)
    (justice : ∀ r, subjectToRight r → ¬ mayOverride r) :
    ¬ (∀ r, civilAuthority r → mayOverride r) := Aquinas.JurisdictionAndCareDisputed.civil_authority_does_not_supersede_the_natural_order_of_parental_care civilAuthority mayOverride subjectToRight ruler office limit justice

/-- III.68.10, arg. 3. Aquinas’s objector treats the greater dependence on God as though it alone selected a human agent entitled to act. The related objection in II–II.10.12 exposes the missing premise of human authorization. -/
theorem a_childs_dependence_on_the_creator_gives_a_human_outsider_authority_only_if_a_further_delegation_is_assumed
    {P : Type}
    (child : P)
    (dependsOnGod outsiderAuthorized : P → Prop)
    (creation : dependsOnGod child)
    (additional : ∀ p, dependsOnGod p → outsiderAuthorized p) :
    outsiderAuthorized child := Aquinas.JurisdictionAndCareDisputed.a_childs_dependence_on_god_does_not_by_itself_identify_the_person_authorized_to_act dependsOnGod outsiderAuthorized child creation additional

/-- III.68.10, ad 3. Aquinas’s reply concerns a child before use of reason. The theological ordering of the person to God is mediated at that stage by natural parental care. An independently choosing person is considered under a different premise in the determination. -/
theorem before_a_child_exercises_independent_reason_aquinas_places_religious_direction_with_the_parents
    {P : Type}
    (child : P)
    (beforeReason entrusted requiresDirection : P → Prop)
    (stage : beforeReason child)
    (naturalCare : ∀ p, beforeReason p → entrusted p)
    (administration : ∀ p, entrusted p → requiresDirection p) :
    requiresDirection child := Aquinas.JurisdictionAndCareDisputed.before_independent_reason_a_childs_religious_care_is_mediated_by_the_parents beforeReason entrusted requiresDirection child stage naturalCare administration

/-- III.68.10, s. c.. Aquinas invokes the prospective rule at Toledo IV canon 57. The canon goes on to impose a different rule on those previously compelled. His reasoning here appeals to its prohibition on a future forced beginning. Neither text thereby supplies a universal account of freedom from coercion in every later case. -/
theorem toledos_prospective_prohibition_excludes_compelling_a_person_to_enter_faith_in_the_case_it_addresses
    {A : Type}
    (proposed : A)
    (forcedBeginning permissible : A → Prop)
    (caseGiven : forcedBeginning proposed)
    (toledo : ∀ a, forcedBeginning a → ¬ permissible a) :
    ¬ permissible proposed := toledo _ caseGiven

/-- III.68.10, co.. The determination expressly distinguishes the case of someone able to choose personally from the case of a child still under parental care. The rule previously proved for the latter case explains why an involuntary baptism would offend justice. The risk that education in the rite will fail is a separate consideration. -/
theorem a_child_without_independent_choice_cannot_be_baptized_lawfully_against_the_parents_will_under_aquinass_natural_care_principle
    {P : Type}
    (child : P)
    (entrusted parentWills baptismInOrder : P → Prop)
    (beforeReason : entrusted child)
    (parentsDecline : ¬ parentWills child)
    (care : ∀ p, entrusted p → baptismInOrder p → parentWills p) :
    ¬ baptismInOrder child := Aquinas.FaithUnbelief.parental_care_constrains_baptism_before_the_use_of_reason entrusted parentWills baptismInOrder child beforeReason parentsDecline care

/-- III.68.11, arg. 1. The objection passes from the greater reach of Christ’s gift to a specific external ministry. Such a transfer requires that every case within the reach of divine grace lie within the reach of human sacramental action. -/
theorem the_superiority_of_christs_gift_in_romans_five_does_not_alone_establish_the_availability_of_a_humanly_administered_rite
    {P : Type}
    (child : P)
    (withinDivineGift withinHumanRite : P → Prop)
    (paul : withinDivineGift child)
    (transfer : ∀ p, withinDivineGift p → withinHumanRite p) :
    withinHumanRite child := transfer _ paul

/-- III.68.11, ad 1. Aquinas expressly allows divine sanctification by privilege despite the conclusion about the outward rite. The Master IV.6 likewise adduces prenatal sanctification without inferring a previously received baptism. This proof concerns the distinction of divine and human agency. -/
theorem the_restriction_on_human_ministry_is_compatible_with_the_divine_gift_of_sanctification_before_birth
    {P : Type}
    (prophet : P)
    (born baptized sanctified : P → Prop)
    (unborn : ¬ born prophet)
    (grace : sanctified prophet)
    (priorBirth : ∀ p, baptized p → born p) :
    sanctified prophet ∧ ¬ baptized prophet := Lombard.exceptional_prenatal_sanctification_does_not_establish_prenatal_baptism prophet born baptized sanctified unborn grace priorBirth

/-- III.68.11, arg. 2. The objection treats the child’s bodily connection with the mother as sufficient for the mother’s act of reception to extend to the child. The relation of connection would need to transfer reception between subjects. -/
theorem the_mothers_washing_would_count_for_the_child_if_the_recipient_were_the_same_subject
    {P : Type}
    (mother child : P)
    (connected : P → P → Prop)
    (washed : P → Prop)
    (connection : connected child mother)
    (maternal : washed mother)
    (transfer : ∀ x y, connected x y → washed y → washed x) :
    washed child := transfer _ _ connection maternal

/-- III.68.11, ad 2. Aquinas distinguishes connection between two bodies from membership in one bodily whole. His determination appeals both to distinct bodies and to distinct souls as subjects of sanctification. In the earlier model the mother’s washing alone cannot be transferred to any other person. -/
theorem bodily_connection_between_mother_and_child_is_distinguished_from_being_one_subject_of_sacramental_reception
    {P : Type}
    (mother child : P)
    (washed : P → Prop)
    (maternal : washed mother)
    (otherSubject : ¬ washed child) :
    ¬ (∀ x y, washed x → washed y) := Aquinas.Tertia.the_washing_of_one_body_does_not_automatically_count_as_washing_another P mother child washed maternal otherSubject

/-- III.68.11, arg. 3. The objection compares the gravity of two projected harms and treats that comparison as licensing a wrongful means. The reconstruction isolates the moral inference. The reply explicitly rejects it. -/
theorem ranking_two_losses_would_license_a_wrongful_means_only_with_an_unrestricted_rule_of_permission
    {A : Type}
    (proposed : A)
    (seeksGreaterGood permissible : A → Prop)
    (proposedEnd : seeksGreaterGood proposed)
    (unrestricted : ∀ a, seeksGreaterGood a → permissible a) :
    permissible proposed := unrestricted _ proposedEnd

/-- III.68.11, ad 3. Aquinas invokes Romans 3 against doing evil for a desired good and explicitly condemns killing a mother to secure baptism for a child. The theorem reconstructs the moral prohibition under its stated premise. It covers this inference in the reply. -/
theorem the_end_sought_does_not_make_the_intentional_killing_of_the_mother_permissible_in_aquinass_argument
    {A : Type}
    (proposed : A)
    (killsMotherForThatEnd permissible : A → Prop)
    (caseGiven : killsMotherForThatEnd proposed)
    (romans : ∀ a, killsMotherForThatEnd a → ¬ permissible a) :
    ¬ permissible proposed := romans _ caseGiven

/-- III.68.11, arg. 4. The objection cites Genesis 38: apparent priority of emergence is followed by a different order of complete birth. Aquinas uses the case to ask what can be known when only a part is manifest. The proof separates an observation from a stronger conclusion about the whole. -/
theorem the_reference_to_tamars_children_raises_a_question_of_what_a_partial_appearance_establishes_about_the_person
    {P : Type}
    (first : P)
    (earlierAppearance firstFullyBorn : P → Prop)
    (genesis : earlierAppearance first ∧ ¬ firstFullyBorn first) :
    ¬ (∀ p, earlierAppearance p → firstFullyBorn p) := fun all => genesis.2 (all _ genesis.1)

/-- III.68.11, ad 4. Aquinas reports a view about uncertainty whether a prior washing counts as reception by the whole person. The existing conditional rule for an uncertain history distinguishes first administration from repetition. This reconstruction covers the logical distinction, leaving the historical obstetric particulars outside the theorem. -/
theorem uncertainty_about_the_extent_of_reception_calls_for_a_conditional_judgment_instead_of_an_assertion_of_repetition
    {P : Type}
    (previouslyBaptized giveNow : P → Prop)
    (conditionalRule : ∀ p, giveNow p ↔ ¬ previouslyBaptized p) :
    (∀ p, previouslyBaptized p → ¬ giveNow p) ∧ (∀ p, ¬ previouslyBaptized p → giveNow p) := Aquinas.OneWashingItsModesAndItsNonrepetition.the_two_branches_of_the_conditional_form_avoid_repetition_whatever_the_truth_of_the_uncertain_history previouslyBaptized giveNow conditionalRule

/-- III.68.11, s. c.. Augustine’s letter to Dardanus supplies the priority of birth to sacramental rebirth. Under this order a not-yet-born person has not received that rebirth through the ordinary rite. The reply distinguishes divine sanctification. -/
theorem augustines_order_of_birth_and_rebirth_excludes_identifying_every_divine_sanctification_with_the_ministered_rite
    {P : Type}
    (child : P)
    (born sacramentallyReborn : P → Prop)
    (dardanus : ∀ p, sacramentallyReborn p → born p)
    (before : ¬ born child) :
    ¬ sacramentallyReborn child := fun h => before (dardanus _ h)

/-- III.68.12, arg. 1. The objection treats a present impediment to rational deliberation as preventing baptism in every case. Its inference requires the current exercise as opposed to a former expressed intention or, on Aquinas’s account, ecclesial presentation under other conditions. -/
theorem requiring_a_current_exercise_of_intention_in_every_case_would_exclude_anyone_currently_unable_to_exercise_it
    {P : Type}
    (person : P)
    (currentlyIntends mayReceive : P → Prop)
    (impediment : ¬ currentlyIntends person)
    (restriction : ∀ p, mayReceive p → currentlyIntends p) :
    ¬ mayReceive person := fun h => impediment (restriction _ h)

/-- III.68.12, ad 1. Aquinas distinguishes lifelong inability with no lucid interval from present or former rational exercise. In the latter case he asks for an intention formed while capable. The earlier model concludes that this evidence can survive a change in present ability. -/
theorem a_prior_expressed_will_can_supply_evidence_in_a_later_period_when_personal_choice_cannot_be_exercised
    {P : Type}
    (person : P)
    (priorIntention presentlyAble evidenceOfConsent : P → Prop)
    (request : priorIntention person)
    (incapacity : ¬ presentlyAble person)
    (continuity : ∀ p, priorIntention p → evidenceOfConsent p) :
    evidenceOfConsent person ∧ ¬ presentlyAble person := Aquinas.Tertia.a_previously_expressed_will_can_be_relevant_during_later_incapacity P person priorIntention presentlyAble evidenceOfConsent request incapacity continuity

/-- III.68.12, arg. 2. The objection compares a human being who lacks present rational exercise with a nonhuman animal. That inference relies on a present operation exhausting the definition of a rational subject, a premise rejected in the reply. -/
theorem from_the_absence_of_present_reason_to_the_absence_of_rational_nature_the_objection_requires_an_identification_of_capacity_and_exercise
    {P : Type}
    (person : P)
    (exercisesReason rationalSubject : P → Prop)
    (impediment : ¬ exercisesReason person)
    (identification : ∀ p, rationalSubject p → exercisesReason p) :
    ¬ rationalSubject person := fun h => impediment (identification _ h)

/-- III.68.12, ad 2. Aquinas treats the inability to exercise a human faculty as accidental in the scholastic sense: compatible with possessing a rational soul. His anthropology thus distinguishes the person from the incapacity that affects an operation. -/
theorem the_impeding_of_an_operation_leaves_open_the_continued_possession_of_a_rational_nature
    {P : Type}
    (person : P)
    (rationalSubject exercisesReason : P → Prop)
    (caseGiven : rationalSubject person ∧ ¬ exercisesReason person) :
    ¬ (∀ p, rationalSubject p → exercisesReason p) := fun all => caseGiven.2 (all _ caseGiven.1)

/-- III.68.12, arg. 3. The objection orders conditions by the degree of impediment and treats ordinary practice regarding sleep as an unrestricted prohibition. It needs a monotone rule across both conditions and no exception to the ordinary case. -/
theorem the_sleeping_persons_case_would_exclude_every_person_with_greater_impairment_only_if_a_single_ranking_determined_the_rule
    {C : Type}
    (sleeping impaired : C)
    (moreImpeded : C → C → Prop)
    (allowed : C → Prop)
    (rank : moreImpeded impaired sleeping)
    (ordinary : ¬ allowed sleeping)
    (transfer : ∀ x y, moreImpeded x y → allowed x → allowed y) :
    ¬ allowed impaired := fun h => ordinary (transfer _ _ rank h)

/-- III.68.12, ad 3. The reply qualifies the ordinary practice in the case of sleep by danger and a prior expressed wish. It recalls Augustine’s report of the baptism of his friend while unaware. The proof concerns the conjunction of the two conditions in the stated rule. -/
theorem the_prior_request_and_the_exceptional_circumstances_are_separate_conditions_in_aquinass_comparison_with_sleep
    {P : Type}
    (person : P)
    (earlierRequest urgent eligibleInSleep : P → Prop)
    (request : earlierRequest person)
    (danger : urgent person)
    (ruleGiven : ∀ p, earlierRequest p → urgent p → eligibleInSleep p) :
    eligibleInSleep person := ruleGiven _ request danger

/-- III.68.12, s. c.. Confessions IV describes Augustine’s friend receiving baptism during illness and later treating it seriously. Aquinas takes the narrative as evidence of an effective reception in a case without present awareness; the narrative alone does not settle every criterion of consent in his determination. -/
theorem augustines_report_about_his_friend_supplies_a_counterexample_to_a_requirement_of_awareness_at_the_instant_of_reception
    {P : Type}
    (friend : P)
    (receivedEffect awareAtTime : P → Prop)
    (narrative : receivedEffect friend ∧ ¬ awareAtTime friend) :
    ¬ (∀ p, receivedEffect p → awareAtTime p) := fun all => narrative.2 (all _ narrative.1)

end Aquinas.ConsentParentalCareAndTheLimitsOfHumanMinistry
