import Scholasticism.Lombard.BaptismalMinistryAndConfirmationArguments
import Scholasticism.Aquinas.SolemnityAndTheCausesOfTheBaptismalEffect

namespace Aquinas.OrdinaryOfficeAndBaptismInNecessity

/-- III.67.1, arg. 1. Matthew 28 couples teaching and baptism. The objection appeals to the deacon’s ministry of the Gospel. Its conclusion depends on identifying that ministry with the sense of teaching that would carry the other office. -/
theorem the_joint_commission_to_teach_and_baptize_entails_a_diaconal_baptismal_office_only_if_the_two_duties_have_identical_extension
    {P : Type}
    (deacon : P)
    (evangelizes baptizesByOffice : P → Prop)
    (ministry : evangelizes deacon)
    (commonScope : ∀ p, evangelizes p → baptizesByOffice p) :
    baptizesByOffice deacon := commonScope _ ministry

/-- III.67.1, ad 1. Aquinas differentiates reading the Gospel and instructing catechumens from authoritatively expounding the Gospel in the sense attributed to the bishop. The division prevents the same term teaching from carrying the conclusion across offices. -/
theorem reading_or_catechizing_can_be_a_ministry_of_the_gospel_without_including_the_bishops_office_of_perfecting_by_instruction
    {P : Type}
    (deacon : P)
    (catechizes perfectsByTeaching : P → Prop)
    (office : catechizes deacon ∧ ¬ perfectsByTeaching deacon) :
    ¬ (∀ p, catechizes p → perfectsByTeaching p) := fun all => office.2 (all _ office.1)

/-- III.67.1, arg. 2. Dionysius assigns purification to deacons, and Ephesians ascribes washing to baptism. The objection assigns the whole rite to the deacon’s ordinary office by classifying it on this single effect. -/
theorem sharing_a_purifying_effect_with_the_deacons_office_would_assign_baptism_to_it_only_if_purification_exhausted_the_rite
    {R : Type}
    (baptism : R)
    (purifies inOffice : R → Prop)
    (ephesians : purifies baptism)
    (exhaustion : ∀ r, purifies r → inOffice r) :
    inOffice baptism := exhaustion _ ephesians

/-- III.67.1, ad 2. The reply uses Dionysius on baptism’s illumination. One office may prepare a catechumen and yet fail to have charge of the whole act by which that person is illuminated. -/
theorem the_illuminating_effect_of_baptism_exceeds_an_office_restricted_to_purifying_and_preparing
    {R : Type}
    (baptism : R)
    (purifies illuminates withinRestrictedOffice : R → Prop)
    (dionysius : purifies baptism ∧ illuminates baptism)
    (limit : ∀ r, withinRestrictedOffice r → ¬ illuminates r) :
    purifies baptism ∧ ¬ withinRestrictedOffice baptism := ⟨dionysius.1,fun h => limit _ h dionysius.2⟩

/-- III.67.1, arg. 3. The received account of Lawrence, a deacon, supplies an occurrence. To infer an ordinary office one must add that his act was done by reason of such an office. The reply supplies an alternative explanation. -/
theorem the_case_of_lawrence_establishes_an_occurrence_without_by_itself_establishing_an_ordinary_office
    {P : Type}
    (lawrence : P)
    (hasBaptized hasOrdinaryOffice : P → Prop)
    (account : hasBaptized lawrence)
    (premise : ∀ p, hasBaptized p → hasOrdinaryOffice p) :
    hasOrdinaryOffice lawrence := premise _ account

/-- III.67.1, ad 3. Aquinas reads Lawrence under the exception expressed in the Gelasian text, with urgent necessity and absence of higher ministers. A rule allowing an action under those conditions does not put every routine occasion under that permission. -/
theorem an_emergency_permission_accounts_for_lawrences_ministry_while_the_rule_for_ordinary_cases_can_remain_in_force
    {C : Type}
    (urgent routine : C)
    (higherAbsent danger permitted : C → Prop)
    (lawrence : higherAbsent urgent ∧ danger urgent)
    (exceptionGiven : ∀ c, higherAbsent c → danger c → permitted c)
    (ordinary : ¬ danger routine)
    (restricted : ∀ c, permitted c → danger c) :
    permitted urgent ∧ ¬ permitted routine := ⟨exceptionGiven _ lawrence.1 lawrence.2,fun h => ordinary (restricted _ h)⟩

/-- III.67.1, s. c.. The Gelasian direction quoted from the Decrees permits a deacon to act without the bishop or presbyter in extreme necessity. Under the rule, mere absence fails to supply the exceptional permission in a routine case. -/
theorem gelasiuss_rule_requires_either_the_higher_ministers_presence_or_the_stated_extreme_necessity_for_the_deacons_permission
    {C : Type}
    (routine : C)
    (higherPresent extreme permitted : C → Prop)
    (ruleOfOffice : ∀ c, permitted c → higherPresent c ∨ extreme c)
    (circumstances : ¬ higherPresent routine ∧ ¬ extreme routine) :
    ¬ permitted routine := fun h => (ruleOfOffice _ h).elim circumstances.1 circumstances.2

/-- III.67.2, arg. 1. The objection takes episcopal succession and the joint commission as a premise for exclusive reservation. The inference needs the further premise that every commissioned act is to be exercised personally and exclusively. -/
theorem giving_two_tasks_to_the_apostles_would_reserve_both_to_bishops_if_the_mode_of_exercising_them_were_identical
    {O : Type}
    (teaching baptism : O)
    (givenToApostles personallyReserved : O → Prop)
    (commission : givenToApostles teaching ∧ givenToApostles baptism)
    (sameMode : ∀ task, givenToApostles task → personallyReserved task) :
    personallyReserved baptism := sameMode _ commission.2

/-- III.67.2, ad 1. Aquinas uses both halves of Paul’s testimony in 1 Corinthians 1 alongside Acts 6 and John 4. Entrusting baptism to others does not mean that Paul himself lacked the power to baptize. A distinction between the principal personal task and a task actually performed suffices. -/
theorem pauls_primary_mission_to_preach_is_compatible_with_his_having_baptized_some_people
    {P : Type}
    (paul : P)
    (chieflySentToBaptize hasBaptized : P → Prop)
    (commission : ¬ chieflySentToBaptize paul)
    (testimony : hasBaptized paul) :
    ¬ (∀ p, hasBaptized p → chieflySentToBaptize p) := fun all => commission (all _ testimony)

/-- III.67.2, arg. 2. The objection associates enrollment with the highest ruler and bishops with apostolic governance. This reaches episcopal exclusivity only by imposing the highest grade on all acts of admission. -/
theorem episcopal_governance_would_reserve_admission_to_the_church_if_every_act_of_admission_required_the_highest_governor
    {P : Type}
    (priest : P)
    (admitsMembers highestGovernor : P → Prop)
    (lowerOffice : ¬ highestGovernor priest)
    (restriction : ∀ p, admitsMembers p → highestGovernor p) :
    ¬ admitsMembers priest := fun h => lowerOffice (restriction _ h)

/-- III.67.2, ad 2. Aquinas applies the distinction of Exodus 18 to the first grade of ecclesial membership. He compares presbyters with the seventy-two in the gloss on Luke 10. His general analogy requires a further theological premise identifying baptism as admission at entry level. -/
theorem the_division_of_greater_and_lesser_matters_in_exodus_permits_admission_at_entry_level_to_belong_to_a_lower_office
    {R : Type}
    (baptism : R)
    (entryMatter withinLesserOffice : R → Prop)
    (entry : entryMatter baptism)
    (allocation : ∀ r, entryMatter r → withinLesserOffice r) :
    withinLesserOffice baptism := allocation _ entry

/-- III.67.2, arg. 3. The objection names the consecration of churches and altars among episcopal duties. It assumes that every rite ranked above such an act on any relevant comparison must be reserved to the same minister. -/
theorem reservation_of_lesser_acts_to_the_bishop_would_reserve_baptism_if_offices_were_allocated_by_one_scale_of_greatness
    {R : Type}
    (baptism altar : R)
    (greater : R → R → Prop)
    (reserved : R → Prop)
    (consecration : reserved altar)
    (rank : greater baptism altar)
    (transfer : ∀ x y, greater x y → reserved y → reserved x) :
    reserved baptism := transfer _ _ rank consecration

/-- III.67.2, ad 3. Aquinas recalls his distinction between necessity and perfection. The prior result on baptism and Eucharist gives an example where initiation is prior to reception of an end and is itself ordered to the latter. Necessity alone cannot rank the ecclesial offices by dignity. -/
theorem the_priority_of_baptism_for_reception_can_coexist_with_a_later_rite_ranked_higher_as_an_end
    {R : Type}
    (baptism eucharist : R)
    (orderedTo precedes : R → R → Prop)
    (endRule : orderedTo baptism eucharist)
    (entry : precedes baptism eucharist)
    (asymmetry : ∀ x y, precedes x y → ¬ precedes y x) :
    orderedTo baptism eucharist ∧ ¬ precedes eucharist baptism := Aquinas.Tertia.the_highest_sacrament_as_end_need_not_be_the_first_in_reception R baptism eucharist orderedTo precedes endRule entry asymmetry

/-- III.67.2, s. c.. Aquinas cites Isidore on the priestly office. Its rationale is supplied by the determination, which reads 1 Corinthians 10 on the one bread and one body. The inference uses distinct premises about the priest’s eucharistic ministry and about admitting members to that unity. -/
theorem the_priest_who_ministers_the_eucharistic_whole_can_have_ordinary_charge_of_the_rite_admitting_its_members
    {P : Type}
    (priest : P)
    (ministersEucharist receivesMembers ordinaryBaptizer : P → Prop)
    (whole : ministersEucharist priest)
    (membership : ∀ p, ministersEucharist p → receivesMembers p)
    (entry : ∀ p, receivesMembers p → ordinaryBaptizer p) :
    ordinaryBaptizer priest := Aquinas.Tertia.responsibility_for_the_sacramental_whole_includes_disposition_of_its_members P priest ministersEucharist receivesMembers ordinaryBaptizer whole membership entry

/-- III.67.3, arg. 1. The objection transfers a constraint on strictly reserved powers of order to baptism. The inference works if the act can never be entrusted to someone without that order. This is the contested classification. -/
theorem assignment_to_the_priestly_office_would_exclude_every_lay_minister_only_if_ordinary_office_were_an_absolute_requirement
    {P : Type}
    (lay : P)
    (ordained canConfer : P → Prop)
    (status : ¬ ordained lay)
    (reservation : ∀ p, canConfer p → ordained p) :
    ¬ canConfer lay := fun h => status (reservation _ h)

/-- III.67.3, ad 1. Aquinas sharply distinguishes the minister’s fault from the sacrament received. In the case he gives, the ordinary permission is absent but the requisite form and act suffice. The person baptized therefore does not need another baptism. -/
theorem a_baptism_conferred_outside_the_ministers_ordinary_permission_can_remain_valid_and_exclude_repetition
    {R : Type}
    (actGiven : R)
    (permitted valid mayRepeat : R → Prop)
    (offense : ¬ permitted actGiven)
    (sacrament : valid actGiven)
    (once : ∀ r, valid r → ¬ mayRepeat r) :
    (¬ permitted actGiven ∧ ¬ mayRepeat actGiven) ∧ ¬ (∀ r, valid r → permitted r) := ⟨⟨offense,once _ sacrament⟩,fun all => offense (all _ sacrament)⟩

/-- III.67.3, arg. 2. The objection argues from the solemn preparations to the more important act. This inference presupposes that if an office has a restriction, every more important act has the same restriction. -/
theorem restriction_of_lesser_preparatory_observances_does_not_settle_the_minister_of_the_greater_rite_without_a_rule_of_monotonicity
    {R : Type}
    (baptism blessing : R)
    (greater : R → R → Prop)
    (restricted : R → Prop)
    (preparation : restricted blessing)
    (rank : greater baptism blessing)
    (transfer : ∀ x y, greater x y → restricted y → restricted x) :
    restricted baptism := transfer _ _ rank preparation

/-- III.67.3, ad 2. Aquinas invokes the difference between the sacramental act and its solemnities. Lombard IV.6 likewise recognizes a baptism in necessity without all preparatory observances. This does not remove their purpose in ordinary celebration. -/
theorem the_restriction_on_solemn_observances_does_not_make_those_observances_conditions_for_an_emergency_baptism
    {R : Type}
    (urgent : R)
    (baptismValid prepared : R → Prop)
    (reception : baptismValid urgent)
    (omitted : ¬ prepared urgent) :
    ¬ (∀ r, baptismValid r → prepared r) := Lombard.a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism urgent baptismValid prepared reception omitted

/-- III.67.3, arg. 3. The objection compares baptism and penance and then extends the reservation of sacramental absolution to baptizing. It depends on an unrestricted transfer between the two means called necessary. -/
theorem a_shared_description_as_necessary_would_transfer_the_rule_about_absolution_only_if_it_determined_the_same_ministerial_conditions
    {R : Type}
    (penance baptism : R)
    (necessary priestRequired : R → Prop)
    (shared : necessary penance ∧ necessary baptism)
    (absolution : priestRequired penance)
    (transfer : ∀ x y, necessary x → necessary y → priestRequired x → priestRequired y) :
    priestRequired baptism := transfer _ _ shared.1 shared.2 absolution

/-- III.67.3, ad 3. Aquinas distinguishes the case of contrition and the extent of remission from the need he attributes to infant baptism. The proof reconstructs the limited point that the ordinary external act and the inward remedy in penance can come apart under his premises. -/
theorem the_possibility_of_contrition_in_the_absence_of_priestly_absolution_undermines_the_claim_of_identical_necessity
    {P : Type}
    (penitent : P)
    (contrite priestlyAbsolution hasRemedy : P → Prop)
    (caseGiven : contrite penitent ∧ ¬ priestlyAbsolution penitent)
    (penance : ∀ p, contrite p → hasRemedy p) :
    hasRemedy penitent ∧ ¬ (∀ p, hasRemedy p → priestlyAbsolution p) := by
  have remedy := penance _ caseGiven.1
  exact ⟨remedy,fun all => caseGiven.2 (all _ remedy)⟩

/-- III.67.3, s. c.. Aquinas cites the traditional concession to Christian laity under necessity. The earlier result about availability needs only one such person in order to disprove the claimed universal requirement. This does not confer the ordinary office. -/
theorem the_permission_in_urgent_necessity_rules_out_the_claim_that_every_capable_minister_must_have_received_orders
    {P : Type}
    (layperson : P)
    (ordained canBaptizeInNeed : P → Prop)
    (status : ¬ ordained layperson)
    (mercy : canBaptizeInNeed layperson) :
    ¬ (∀ p, canBaptizeInNeed p → ordained p) := Aquinas.Tertia.universal_availability_in_need_rules_out_an_absolute_ordained_minister_requirement P layperson ordained canBaptizeInNeed status mercy

/-- III.67.4, arg. 1. The objection takes a canon attributed to Carthage that addresses public teaching and baptizing and couples it with 1 Corinthians 14. An unqualified reading excludes even an emergency. The reply limits the scope of the prohibition. -/
theorem the_conciliar_restriction_on_presumption_would_exclude_emergency_baptism_only_under_an_unqualified_reading
    {C : Type}
    (urgent : C)
    (publicOrdinary forbidden : C → Prop)
    (canon : ∀ c, publicOrdinary c → forbidden c)
    (extension : publicOrdinary urgent) :
    forbidden urgent := canon _ extension

/-- III.67.4, ad 1. Lombard IV.6 c.1 puts the exceptional permission near a prohibition addressed to a woman, however learned or holy. Aquinas distinguishes public from private teaching and solemn administration from the emergency. The shared rule separates urgent permission from a general grant based on personal holiness. -/
theorem the_rule_about_the_ordinary_public_ministry_can_coexist_with_the_permission_in_necessity_even_for_one_without_that_office
    {C : Type}
    (urgent routine : C)
    (priestsAbsent danger permission permittedWoman holy : C → Prop)
    (circumstances : priestsAbsent urgent ∧ danger urgent)
    (exceptionGiven : ∀ x, priestsAbsent x → danger x → permission x)
    (ordinary : ¬ danger routine)
    (layLimit : ∀ x, permission x → danger x)
    (womanRule : ∀ x, permittedWoman x → danger x)
    (holyCase : holy routine) :
    (permission urgent ∧ ¬ permission routine) ∧ (holy routine ∧ ¬ permittedWoman routine) ∧ ¬ (∀ x, holy x → permittedWoman x) := Lombard.the_permission_to_baptize_when_the_priests_are_absent_and_danger_is_imminent_does_not_establish_an_ordinary_office urgent routine priestsAbsent danger permission permittedWoman holy circumstances exceptionGiven ordinary layLimit womanRule holyCase

/-- III.67.4, arg. 2. The objection associates solemn baptism with pastoral governance and applies the hierarchical reading of 1 Timothy 2 to every case. This requires treating an emergency minister as exercising that same pastoral office. -/
theorem a_requirement_for_prelacy_would_apply_to_every_minister_only_if_every_baptism_exercised_that_office
    {P : Type}
    (woman : P)
    (prelate emergencyMinister : P → Prop)
    (office : ¬ prelate woman)
    (transfer : ∀ p, emergencyMinister p → prelate p) :
    ¬ emergencyMinister woman := fun h => office (transfer _ h)

/-- III.67.4, ad 2. Aquinas confines the demand for the pastor or someone acting in his stead to solemn administration. The urgent case can be valid without that ordinary pastoral relation. -/
theorem the_requirement_for_the_shepherd_or_delegate_in_solemn_administration_need_not_extend_to_emergencies
    {R : Type}
    (caseGiven : R)
    (emergency valid fromPastor : R → Prop)
    (necessity : emergency caseGiven ∧ ¬ fromPastor caseGiven)
    (exceptionGiven : ∀ r, emergency r → valid r) :
    ¬ (∀ r, valid r → fromPastor r) := fun all => necessity.2 (all _ (exceptionGiven _ necessity.1))

/-- III.67.4, arg. 3. The objection associates the baptismal water with the womb and the minister with a father. Its inference needs to transfer the requirements of natural fatherhood to everyone who serves as an instrument in spiritual regeneration. -/
theorem the_analogy_with_paternity_imposes_a_restriction_only_if_natural_and_instrumental_generation_have_identical_requirements
    {P : Type}
    (woman : P)
    (naturalFather canMinister : P → Prop)
    (naturalCase : ¬ naturalFather woman)
    (transfer : ∀ p, canMinister p → naturalFather p) :
    ¬ canMinister woman := fun h => naturalCase (transfer _ h)

/-- III.67.4, ad 3. Aquinas’s disputed natural philosophy of generation belongs to the historical objection and reply. His sacramental inference is that both man and woman act instrumentally in Christ’s power in the case of necessity. It therefore does not depend on assigning the same biological role to both. -/
theorem christs_instrumental_agency_is_shared_by_the_ministers_regardless_of_the_natural_roles_invoked_in_the_objection
    {P : Type}
    (woman man : P)
    (servesAsInstrument canMinister : P → Prop)
    (shared : servesAsInstrument woman ∧ servesAsInstrument man)
    (power : ∀ p, servesAsInstrument p → canMinister p) :
    canMinister woman ∧ canMinister man := ⟨power _ shared.1,power _ shared.2⟩

/-- III.67.4, s. c.. The counterauthority reported as Urban recognizes a trinitarian baptism given by a woman under necessity. One such recognized instance suffices to refute the contrary universal claim. Aquinas treats a separate priority of ministers in his determination. -/
theorem urbans_ruling_supplies_a_counterexample_to_unconditional_invalidity_based_on_the_ministers_sex
    {R : Type}
    (instanceGiven : R)
    (womanMinisters trinitarian urgent valid : R → Prop)
    (caseGiven : womanMinisters instanceGiven ∧ trinitarian instanceGiven ∧ urgent instanceGiven)
    (urban : ∀ r, womanMinisters r → trinitarian r → urgent r → valid r) :
    ¬ (∀ r, womanMinisters r → ¬ valid r) := fun all => all _ caseGiven.1 (urban _ caseGiven.1 caseGiven.2.1 caseGiven.2.2)

end Aquinas.OrdinaryOfficeAndBaptismInNecessity
