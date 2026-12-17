import Scholasticism.Aquinas.SupplementScopeOfBenefit

namespace Aquinas.Supplement

/-- ST Suppl. 71.9. Fasting compared with prayer and almsgiving (objection 1). -/
theorem greater_penal_cost_to_the_agent_need_not_imply_greater_transfer_to_a_beneficiary
    (costFast costPrayer transferFast transferPrayer : Nat)
    (moreCost : costPrayer < costFast)
    (noGreaterTransfer : transferFast ≤ transferPrayer)
    : costPrayer < costFast ∧ ¬ transferPrayer < transferFast := by omega

/-- ST Suppl. 71.9. Reconciling Gregory’s four with Augustine’s three (objection 2). -/
theorem a_fourth_practice_can_be_an_effective_suffrage_without_being_intrinsically_one_of_the_three_chief_forms
    (E : Type)
    (fasting : E)
    (useful intrinsicallyChief : E → Prop)
    (gregoryAndAugustine : useful fasting ∧ ¬ intrinsicallyChief fasting)
    : ¬ (∀ w, useful w → intrinsicallyChief w) := fun h => gregoryAndAugustine.2 (h fasting gregoryAndAugustine.1)

/-- ST Suppl. 71.9. Baptism and sacramental efficacy (objection 3). -/
theorem priority_in_effect_for_a_recipient_does_not_establish_priority_in_communicating_an_effect_to_another
    (E : Type)
    (baptism : E)
    (efficaciousForRecipient transferableFromRite : E → Prop)
    (sacramentalDistinction : efficaciousForRecipient baptism ∧ ¬ transferableFromRite baptism)
    : ¬ (∀ r, efficaciousForRecipient r → transferableFromRite r) := fun h => sacramentalDistinction.2 (h baptism sacramentalDistinction.1)

/-- ST Suppl. 71.9. The disputed formulation in 1 Corinthians 15:29 (objection 4). -/
theorem a_report_of_baptism_on_behalf_of_others_licenses_the_practice_only_if_the_apostle_endorses_the_reported_belief
    (E : Type)
    (practice : E)
    (reported endorsed : E → Prop)
    (secondGloss : reported practice ∧ ¬ endorsed practice)
    : ¬ (∀ p, reported p → endorsed p) := fun h => secondGloss.2 (h practice secondGloss.1)

/-- ST Suppl. 71.9. What is common to different Masses? (objection 5). -/
theorem identity_of_the_offered_sacrifice_does_not_establish_identity_of_all_the_prayers_in_two_masses
    (E : Type)
    (general funeral : E)
    (sacrifice prayers : E → Nat)
    (oneSacrifice : sacrifice general = sacrifice funeral)
    (distinctPrayer : prayers general ≠ prayers funeral)
    : ¬ (∀ x y, sacrifice x = sacrifice y → prayers x = prayers y) := fun h => distinctPrayer (h general funeral oneSacrifice)

/-- ST Suppl. 71.9. Wax and oil in the sermon on the departed (objection 6). -/
theorem an_offering_of_wax_or_oil_need_not_add_a_new_principal_class_if_it_is_an_instance_of_almsgiving
    (E : Type)
    (wax oil : E)
    (offering alms : E → Prop)
    (waxCase : offering wax ∧ alms wax)
    (oilCase : offering oil ∧ alms oil)
    : (offering wax ∧ alms wax) ∧ (offering oil ∧ alms oil) := ⟨waxCase, oilCase⟩

inductive PrincipalSuffrage where | eucharisticOffering | almsgiving | prayer
inductive BondOfSuffrage where | charityInCommunion | directedIntention
def principalBond : PrincipalSuffrage → BondOfSuffrage
  | .eucharisticOffering | .almsgiving => .charityInCommunion
  | .prayer => .directedIntention
theorem the_three_principal_practices_realize_two_distinct_bonds_charity_in_communion_and_directed_petition
    (practice : PrincipalSuffrage) :
    (principalBond practice = .directedIntention ↔ practice = .prayer) ∧
    (principalBond practice = .charityInCommunion ↔
      practice = .eucharisticOffering ∨ practice = .almsgiving) := by
  cases practice <;> simp [principalBond]

/-- ST Suppl. 71.9. Which comparison matters for another person? (reply 1). -/
theorem comparative_medicinal_value_and_comparative_transferability_measure_different_effects
    (E : Type)
    (fast alms : E)
    (medicinal communicative : E → Nat)
    (contrastingOrder : medicinal alms < medicinal fast ∧ communicative fast < communicative alms)
    : ¬ (∀ x y, medicinal x < medicinal y → communicative x < communicative y) := fun h => (Nat.not_lt_of_ge (Nat.le_of_lt contrastingOrder.2)) (h alms fast contrastingOrder.1)

/-- ST Suppl. 71.9. Enumerating chief forms and other useful practices (reply 2). -/
theorem an_external_intention_can_qualify_a_fast_without_being_an_intrinsic_feature_of_fasting
    (E : Type)
    (fast : E)
    (directed intrinsicallyDirected : E → Prop)
    (occasion : directed fast ∧ ¬ intrinsicallyDirected fast)
    : ¬ (∀ a, directed a → intrinsicallyDirected a) := fun h => occasion.2 (h fast occasion.1)

/-- ST Suppl. 71.9. Regeneration and the sacrament of union (reply 3). -/
theorem the_recipient_limit_on_baptismal_regeneration_does_not_limit_every_meritorious_act_of_its_minister
    (E : Type)
    (baptized other : E)
    (regenerationFromRite : E → Prop)
    (benefitFromMinistersAct : E → Prop)
    (recipientEffect : regenerationFromRite baptized)
    (otherCase : ¬ regenerationFromRite other ∧ benefitFromMinistersAct other)
    : baptized ≠ other ∧ benefitFromMinistersAct other := ⟨fun h => otherCase.1 (h ▸ recipientEffect), otherCase.2⟩

/-- ST Suppl. 71.9. Two glosses on 1 Corinthians 15:29 (reply 4). -/
theorem the_reading_from_christs_resurrection_connects_forgiveness_to_resurrection_without_requiring_proxy_baptism
    (humanRise christRise forgiveness : Prop)
    (paulineInference : ¬ humanRise → ¬ christRise)
    (baptismalPremise : forgiveness → christRise)
    : ¬ humanRise → ¬ forgiveness := fun noHuman forgiven => paulineInference noHuman (baptismalPremise forgiven)

/-- ST Suppl. 71.9. Mass as sacrifice and prayer (reply 5). -/
theorem an_identical_sacrifice_allows_differences_from_prayer_intention_devotion_and_intercession
    (E : Type)
    (general funeral : E)
    (sacrificialGood targetedPetition : E → Nat)
    (sacrifice : sacrificialGood general = sacrificialGood funeral)
    (special : targetedPetition general < targetedPetition funeral)
    : sacrificialGood general = sacrificialGood funeral ∧ targetedPetition general ≠ targetedPetition funeral := ⟨sacrifice, Nat.ne_of_lt special⟩

/-- ST Suppl. 71.9. Classifying candles and oil by their use (reply 6). -/
theorem dedicating_material_offerings_to_worship_or_to_the_use_of_the_faithful_can_bring_them_under_alms
    (E : Type)
    (gift : E)
    (forWorship forFaithful alms : E → Prop)
    (uses : forWorship gift ∨ forFaithful gift)
    (first : ∀ g, forWorship g → alms g)
    (second : ∀ g, forFaithful g → alms g)
    : alms gift := uses.elim (first gift) (second gift)

/-- ST Suppl. 71.10. The grant described in crusade preaching (objection 1). -/
theorem a_publicly_named_departed_beneficiary_would_lack_the_promised_benefit_if_no_form_could_extend_to_the_departed
    (E : Type)
    (named : E)
    (publicGrant mayBenefit : E → Prop)
    (practice : publicGrant named)
    (noDeception : ∀ p, publicGrant p → mayBenefit p)
    : mayBenefit named := noDeception named practice

/-- ST Suppl. 71.10. Private merit and the common treasury (objection 2). -/
theorem a_fortiori_transfer_from_a_private_work_to_common_merit_depends_on_the_communitys_actual_application
    (E : Type)
    (recipient : E)
    (privateAid commonAid communityDesignates : E → Prop)
    (privateCase : privateAid recipient)
    (form : communityDesignates recipient)
    (transfer : ∀ p, privateAid p → communityDesignates p → commonAid p)
    : commonAid recipient := transfer recipient privateCase form

/-- ST Suppl. 71.10. The sense of ecclesiastical jurisdiction (objection 3). -/
theorem membership_within_the_churchs_sphere_of_suffrages_does_not_itself_authorize_every_applicant_to_designate_a_beneficiary
    (E : Type)
    (deceased : E)
    (availableForSuffrage individuallyAssignable : E → Prop)
    (restrictedForm : availableForSuffrage deceased ∧ ¬ individuallyAssignable deceased)
    : ¬ (∀ p, availableForSuffrage p → individuallyAssignable p) := fun h => restrictedForm.2 (h deceased restrictedForm.1)

/-- ST Suppl. 71.10. The person who carries out the cause of the grant (contrary argument 1). -/
theorem inability_to_perform_the_prescribed_work_excludes_a_direct_grant_to_its_doer
    (E : Type)
    (departed : E)
    (doesWork directlyReceives : E → Prop)
    (condition : ∀ p, directlyReceives p → doesWork p)
    (unable : ¬ doesWork departed)
    : ¬ directlyReceives departed := fun h => unable (condition departed h)

/-- ST Suppl. 71.10. The limit on a prelate’s discretion (contrary argument 2). -/
theorem the_need_for_a_fitting_cause_excludes_indiscriminate_grant_of_the_proposed_release
    (E : Type)
    (instanceCase : E)
    (fittingCause authorized : E → Prop)
    (prerequisite : ∀ c, authorized c → fittingCause c)
    (arbitrary : ¬ fittingCause instanceCase)
    : ¬ authorized instanceCase := fun h => arbitrary (prerequisite instanceCase h)

inductive IndulgenceFormula where | doerOnly | doerAndDesignatedDeparted
def indirectApplication (formula : IndulgenceFormula) (fittingCause completedWork designated : Prop) : Prop :=
  match formula with
  | .doerOnly => False
  | .doerAndDesignatedDeparted => fittingCause ∧ completedWork ∧ designated
theorem only_a_grant_whose_terms_extend_to_a_designated_departed_beneficiary_has_the_indirect_effect_in_the_sources_example
    (formula : IndulgenceFormula) (cause work named : Prop) :
    indirectApplication formula cause work named ↔
      formula = .doerAndDesignatedDeparted ∧ cause ∧ work ∧ named := by
  cases formula <;> simp [indirectApplication]

end Aquinas.Supplement
