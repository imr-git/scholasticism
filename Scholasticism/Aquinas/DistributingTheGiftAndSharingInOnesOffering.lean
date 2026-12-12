import Scholasticism.Aquinas.WordsConferredOfficeAndTheInstantOfConcelebration

namespace Aquinas.DistributingTheGiftAndSharingInOnesOffering

/-- III.82.3, arg. 1. Aquinas reads Lawrence’s words to Sixtus as testimony to distributing the blood. The objection adds a transfer from equal dignity of the kinds to their administration. -/
theorem the_deacons_ministry_of_the_chalice_would_extend_to_the_body_only_if_equal_sacred_dignity_fixed_the_minister_of_each_kind
    {K : Type}
    (cup loaf : K)
    (equalDignity : K → K → Prop)
    (deaconDistributes : K → Prop)
    (exampleGiven : deaconDistributes cup)
    (regard : equalDignity cup loaf)
    (transfer : ∀ x y, equalDignity x y → deaconDistributes x → deaconDistributes y) :
    deaconDistributes loaf := transfer _ _ regard exampleGiven

/-- III.82.3, ad 1. Aquinas makes a further distinction between ordinarily serving the chalice and touching the bread in an emergency under direction. The prior condition shared with Lombard IV.24 is that ministerial distribution can belong to someone outside the priestly office. -/
theorem the_deacons_share_in_distribution_does_not_confer_the_priests_ability_to_consecrate
    {P G : Type}
    (deacon priest : P)
    (offering : G)
    (distributes consecrates : P → G → Prop)
    (priestly : P → Prop)
    (assistance : distributes deacon offering)
    (lesser : ¬ priestly deacon)
    (altar : consecrates priest offering)
    (norm : ∀ p g, consecrates p g → priestly p) :
    (distributes deacon offering ∧ ¬ consecrates deacon offering) ∧ (consecrates priest offering ∧ deacon ≠ priest) := Lombard.the_levitical_precedent_distinguishes_distribution_in_service_from_the_priests_consecration deacon priest offering distributes consecrates priestly assistance lesser altar norm

/-- III.82.3, arg. 2. The objection distinguishes consecration from use and restricts the office to the former. The reply questions the proposed boundary of the office. -/
theorem completion_of_the_sacrament_before_distribution_excludes_distribution_from_the_priests_office_only_if_his_office_ends_at_completion
    {A : Type}
    (handingOn : A)
    (completes properOffice : A → Prop)
    (laterUse : ¬ completes handingOn)
    (exhaustion : ∀ a, properOffice a → completes a) :
    ¬ properOffice handingOn := fun h => laterUse (exhaustion _ h)

/-- III.82.3, ad 2. Aquinas refers back to the example of Christ and to the office of giving the gift to the people. The acts can be distinct in time while sharing an appropriate minister. -/
theorem distinct_acts_of_consecration_and_subsequent_distribution_can_fall_under_one_priestly_office
    {P A : Type}
    (priest : P)
    (consecration distribution : A)
    (proper : P → A → Prop)
    (different : consecration ≠ distribution)
    (altar : proper priest consecration)
    (handover : proper priest distribution) :
    ∃ p, proper p consecration ∧ proper p distribution ∧ consecration ≠ distribution := ⟨priest,altar,handover,different⟩

/-- III.82.3, arg. 3. The objection compares the Eucharist to chrism under one theological description, then extends the reservation by an unrestricted rule. -/
theorem the_analogy_with_confirmation_requires_transferring_an_episcopal_reservation_to_every_gift_with_perfective_power
    {R : Type}
    (chrism meal : R)
    (perfective reserved : R → Prop)
    (shared : perfective chrism ∧ perfective meal)
    (anointing : reserved chrism)
    (parity : ∀ r s, perfective r → perfective s → reserved r → reserved s) :
    reserved meal := parity _ _ shared.1 shared.2 anointing

/-- III.82.3, ad 3. Aquinas distinguishes perfecting a person considered in himself from perfecting him in a relation to others. The shared category of perfection cannot identify both assignments. -/
theorem an_individuals_perfection_in_union_with_christ_and_perfection_relative_to_others_can_have_different_ministerial_reservations
    {R : Type}
    (meal commissioning : R)
    (perfective reserved : R → Prop)
    (common : perfective meal ∧ perfective commissioning)
    (office : ¬ reserved meal ∧ reserved commissioning) :
    (perfective meal ∧ ¬ reserved meal) ∧ (perfective commissioning ∧ reserved commissioning) ∧ ¬ (∀ r, perfective r → reserved r) := ⟨⟨common.1,office.1⟩,⟨common.2,office.2⟩,fun h => office.1 (h _ common.1)⟩

/-- III.82.3, s. c.. The cited text rebukes priests who hand the gift to others to carry to the sick and requires the presbyter himself to communicate them. The stated case supplies the limited scope of the inference. -/
theorem the_synodal_rejection_of_delegating_the_rite_for_the_sick_assigns_the_personal_minister_in_the_case_it_names
    {P E : Type}
    (priest : P)
    (sickCall : E)
    (charged shouldAttend : P → E → Prop)
    (caseGiven : charged priest sickCall)
    (canon : ∀ p e, charged p e → shouldAttend p e) :
    shouldAttend priest sickCall := canon _ _ caseGiven

/-- III.82.3, co.. Aquinas explains the ordinary distributor by Christ’s example, mediation between God and the people, and consecration of the hands. The necessity exception concerns touching the species and need not assign the ordinary office. -/
theorem an_exceptional_need_to_prevent_loss_does_not_establish_an_ordinary_office_of_distribution
    {E : Type}
    (rescue : E)
    (need ordinary mayTouch : E → Prop)
    (risk : need rescue)
    (exceptional : ¬ ordinary rescue)
    (rule : ∀ e, need e → mayTouch e) :
    (∃ e, mayTouch e ∧ ¬ ordinary e) ∧ ¬ (∀ e, mayTouch e → ordinary e) := by
  have witness := Aquinas.Tertia.emergency_contact_is_compatible_with_the_ordinary_reservation_of_distribution E rescue need ordinary mayTouch risk exceptional rule
  exact ⟨witness,fun h => witness.elim (fun e p => p.2 (h e p.1))⟩

/-- III.82.4, arg. 1. The bishop who consecrates chrism need not be anointed in that act. The inference extends a rule about one material to all consecrations. -/
theorem the_example_of_consecrating_chrism_would_apply_to_the_meal_only_if_every_consecrated_material_had_the_same_rule_of_subsequent_use
    {R : Type}
    (chrism meal : R)
    (consecratedMaterial obligatoryUse : R → Prop)
    (common : consecratedMaterial chrism ∧ consecratedMaterial meal)
    (oil : ¬ obligatoryUse chrism)
    (parallel : ∀ r s, consecratedMaterial r → consecratedMaterial s → obligatoryUse r → obligatoryUse s) :
    ¬ obligatoryUse meal := fun h => oil (parallel _ _ common.2 common.1 h)

/-- III.82.4, ad 1. The additional feature is the celebrant’s relation to the sacrifice. Sharing the consecration of a material does not exhaust the Eucharistic case. -/
theorem a_consecration_of_materials_that_is_simultaneously_a_sacrifice_can_have_a_condition_not_found_in_the_consecration_of_oil
    {R : Type}
    (chrism meal : R)
    (consecrated sacrifice requiresParticipation : R → Prop)
    (common : consecrated chrism ∧ consecrated meal)
    (difference : ¬ sacrifice chrism ∧ sacrifice meal)
    (norm : ∀ r, sacrifice r → requiresParticipation r) :
    (consecrated meal ∧ requiresParticipation meal) ∧ ¬ (∀ r, consecrated r → sacrifice r) := ⟨⟨common.2,norm _ difference.2⟩,fun h => difference.1 (h _ common.1)⟩

/-- III.82.4, arg. 2. Baptism is effected in use. To project the prohibition here the objector needs the communicant’s receiving to constitute the very same act as consecrating. -/
theorem the_self_baptism_argument_applies_to_communion_only_if_the_same_person_is_agent_and_patient_of_the_sacrament_making_act
    {A : Type}
    (receiving : A)
    (selfAsAgentAndPatient forbidden : A → Prop)
    (identityClaim : selfAsAgentAndPatient receiving)
    (prohibition : ∀ a, selfAsAgentAndPatient a → forbidden a) :
    forbidden receiving := prohibition _ identityClaim

/-- III.82.4, ad 2. Bread and wine are the termini of consecration. The celebrant’s subsequent use properly names a person receiving. Their different objects block the inference to self-consecration. -/
theorem the_celebrant_who_later_receives_is_not_the_material_on_which_his_earlier_consecrating_act_terminates
    {A O : Type}
    (consecration reception : A)
    (bread priest : O)
    (terminus : A → O)
    (first : terminus consecration = bread)
    (later : terminus reception = priest)
    (distinction : bread ≠ priest) :
    terminus consecration ≠ terminus reception ∧ consecration ≠ reception := by
  have different : terminus consecration ≠ terminus reception := fun h => distinction (first.symm.trans (h.trans later))
  exact ⟨different,fun h => different (congrArg terminus h)⟩

/-- III.82.4, arg. 3. The objector appeals to a form whose appearance makes it unsuitable to take as food. Whether the habitual duty admits an exceptional case is the question. -/
theorem the_extraordinary_appearance_supplies_an_objection_to_an_unqualified_rule_of_eating_under_every_appearance
    {E : Type}
    (apparition : E)
    (suitable shouldConsume : E → Prop)
    (extraordinary : ¬ suitable apparition)
    (condition : ∀ e, shouldConsume e → suitable e) :
    ¬ shouldConsume apparition := fun h => extraordinary (condition _ h)

/-- III.82.4, ad 3. Aquinas exempts the extraordinary case from transgression and counsels renewed consecration and reception. That counsel need not deny the duty in an ordinary case. -/
theorem the_exception_for_an_extraordinary_appearance_leaves_open_fulfillment_at_a_further_ordinary_celebration
    {E : Type}
    (apparition ordinary : E)
    (liableForOmission takeCounseled : E → Prop)
    (exceptionRule : ¬ liableForOmission apparition)
    (counsel : takeCounseled ordinary)
    (contrastRule : ¬ takeCounseled apparition) :
    (¬ liableForOmission apparition ∧ takeCounseled ordinary) ∧ ordinary ≠ apparition := ⟨⟨exceptionRule,counsel⟩,fun h => contrastRule (h ▸ counsel)⟩

/-- III.82.4, s. c.. Toledo XII.5 makes a priest participate every time he offers. The same personal and occasional scope established at III.80.12 applies directly. -/
theorem toledos_obligation_follows_each_offering_of_the_priest_who_sacrifices_and_has_a_more_limited_subject_than_all_present
    {P E : Type}
    (priest lay : P)
    (offering : E)
    (consecrates bound : P → E → Prop)
    (office : consecrates priest offering)
    (other : ¬ consecrates lay offering)
    (norm : ∀ p e, bound p e ↔ consecrates p e) :
    bound priest offering ∧ ¬ bound lay offering ∧ ¬ (∀ p, bound p offering) := Aquinas.ThePreceptItsOccasionsAndTheWholenessOfTheGift.requiring_a_celebrant_to_receive_both_kinds_at_every_offering_does_not_of_itself_impose_the_same_duty_on_every_other_recipient priest lay offering consecrates bound office other norm

/-- III.82.4, co.. Aquinas combines Augustine on outward sacrifice as the sign of inner self-offering, Dionysius on first participating in what one gives, and 1 Corinthians 10 on those who eat sharing in the altar. Each supplies a distinct premise. -/
theorem the_priests_eating_can_express_his_interior_self_offering_as_well_as_his_participation_in_the_altar
    {P : Type}
    (priest : P)
    (consecrates offers called mustReceive displaysSelfOffering : P → Prop)
    (act : consecrates priest)
    (sacrifice : ∀ p, consecrates p → offers p)
    (part : ∀ p, offers p → called p)
    (eating : ∀ p, called p → mustReceive p)
    (inward : ∀ p, offers p → displaysSelfOffering p) :
    mustReceive priest ∧ displaysSelfOffering priest := ⟨Aquinas.Tertia.the_celebrant_is_to_participate_in_the_offering_he_makes P priest consecrates offers called mustReceive act sacrifice part eating,inward _ (sacrifice _ act)⟩

end Aquinas.DistributingTheGiftAndSharingInOnesOffering
