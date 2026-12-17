theory Aquinas_SupplementChoiceAndGraveFear
  imports Aquinas_SupplementOathsAndPresumptions
begin

lemma exclusion_of_absolute_coercion_from_acts_of_free_choice_applies_to_consent:
  fixes consent :: "'e"
    and actOfFreeChoice absolutelyCompelled :: "'e \<Rightarrow> bool"
  assumes "actOfFreeChoice consent"
      "(\<forall> x. actOfFreeChoice x \<longrightarrow> \<not> absolutelyCompelled x)"
  shows "\<not> absolutelyCompelled consent"
  using assms by blast

lemma a_principle_wholly_external_to_the_patient_is_incompatible_with_an_act_originating_in_their_will:
  fixes assent :: "'e"
    and internalContribution externallyForced :: "'e \<Rightarrow> bool"
  assumes "internalContribution assent"
      "(\<forall> x. externallyForced x \<longrightarrow> \<not> internalContribution x)"
  shows "\<not> externallyForced assent"
  using assms by blast

lemma augustines_rule_on_unavoidable_acts_excludes_fault_in_an_absolutely_irresistible_event:
  fixes event :: "'e"
    and absolutelyForced avoidable culpable :: "'e \<Rightarrow> bool"
  assumes "absolutelyForced event"
      "(\<forall> x. absolutelyForced x \<longrightarrow> \<not> avoidable x)"
      "(\<forall> x. culpable x \<longrightarrow> avoidable x)"
  shows "\<not> culpable event"
  using assms by blast

lemma a_dominating_force_excludes_free_consent_under_the_description_that_removes_the_agents_own_direction:
  fixes event :: "'e"
    and heldWithinAnotherBounds selfDirected freeConsent :: "'e \<Rightarrow> bool"
  assumes "heldWithinAnotherBounds event"
      "(\<forall> x. heldWithinAnotherBounds x \<longrightarrow> \<not> selfDirected x)"
      "(\<forall> x. freeConsent x \<longrightarrow> selfDirected x)"
  shows "\<not> freeConsent event"
  using assms by blast

lemma an_impediment_that_actually_blocks_a_marriage_must_be_possible:
  fixes caseAtIssue :: "'e"
    and blocksMarriage possibleUnderFear :: "'e \<Rightarrow> bool"
  assumes "blocksMarriage caseAtIssue"
      "(\<forall> x. blocksMarriage x \<longrightarrow> possibleUnderFear x)"
  shows "(\<exists> x. possibleUnderFear x)"
  using assms by blast

lemma the_practice_of_contractual_rescission_supplies_a_case_of_choice_under_fear:
  fixes agreement :: "'e"
    and rescindedForFear involvesChoiceUnderFear :: "'e \<Rightarrow> bool"
  assumes "rescindedForFear agreement"
      "(\<forall> x. rescindedForFear x \<longrightarrow> involvesChoiceUnderFear x)"
  shows "(\<exists> x. involvesChoiceUnderFear x)"
  using assms by blast

lemma steadfastness_would_exclude_all_fear_if_it_amounted_to_the_absence_of_any_apprehension_of_danger:
  fixes person :: "'e"
    and steadfast troubled afraid :: "'e \<Rightarrow> bool"
  assumes "steadfast person"
      "(\<forall> x. steadfast x \<longrightarrow> \<not> troubled x)"
      "(\<forall> x. afraid x \<longrightarrow> troubled x)"
  shows "\<not> afraid person"
  using assms by blast

lemma enduring_the_greatest_fear_would_exclude_response_to_lesser_dangers_only_under_a_uniform_dominance_rule:
  fixes death lesser :: "'e"
    and rank :: "'e \<Rightarrow> nat"
    and influencesChoice :: "'e \<Rightarrow> bool"
  assumes "rank lesser \<le> rank death"
      "\<not> influencesChoice death"
      "(\<forall> x y. rank x \<le> rank y \<longrightarrow> influencesChoice x \<longrightarrow> influencesChoice y)"
  shows "\<not> influencesChoice lesser"
  using assms by blast

lemma excluding_loss_of_reputation_as_a_ground_for_relief_excludes_other_harms_only_if_their_practical_character_is_the_same:
  fixes disgrace otherDanger :: "'e"
    and qualifies :: "'e \<Rightarrow> bool"
    and noLessWeight :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> qualifies disgrace"
      "noLessWeight disgrace otherDanger"
      "(\<forall> x y. noLessWeight x y \<longrightarrow> qualifies y \<longrightarrow> qualifies x)"
  shows "\<not> qualifies otherDanger"
  using assms by blast

lemma a_steadfast_persons_refusal_of_sin_excludes_every_promise_under_fear_only_if_all_such_promises_are_lies:
  fixes steadfastPerson :: "'e"
    and promisesUnderFear lies :: "'e \<Rightarrow> bool"
  assumes "\<not> lies steadfastPerson"
      "(\<forall> x. promisesUnderFear x \<longrightarrow> lies x)"
  shows "\<not> promisesUnderFear steadfastPerson"
  using assms by blast

lemma the_scriptural_examples_of_abraham_and_isaac_refute_a_universal_incompatibility_of_fear_and_constancy:
  fixes abraham isaac :: "'e"
    and steadfast affectedByFear :: "'e \<Rightarrow> bool"
  assumes "steadfast abraham \<and> steadfast isaac"
      "affectedByFear abraham \<and> affectedByFear isaac"
  shows "((\<exists> x. steadfast x \<and> affectedByFear x)) \<and> \<not> ((\<forall> x. steadfast x \<longrightarrow> \<not> affectedByFear x))"
  using assms by blast

lemma the_steadfast_sailors_choice_under_threat_exemplifies_fear_affecting_a_deliberate_act:
  fixes sailor :: "'e"
    and steadfast choosesToAvoidShipwreck influencedByFear :: "'e \<Rightarrow> bool"
  assumes "steadfast sailor"
      "choosesToAvoidShipwreck sailor"
      "(\<forall> x. choosesToAvoidShipwreck x \<longrightarrow> influencedByFear x)"
  shows "(\<exists> x. steadfast x \<and> influencedByFear x)"
  using assms by blast

definition steadfast_ground_to_yield :: "nat \<Rightarrow> nat \<Rightarrow> bool \<Rightarrow> bool" where
  "steadfast_ground_to_yield accepted threatened credible \<longleftrightarrow> credible \<and> accepted < threatened"

lemma credible_danger_and_a_strictly_lesser_loss_jointly_distinguish_the_steadfast_case_from_rashness_and_obstinacy:
  fixes lesser greater :: nat
  assumes "lesser < greater"
  shows "steadfast_ground_to_yield lesser greater True \<and>
    \<not> steadfast_ground_to_yield greater lesser True \<and> \<not> steadfast_ground_to_yield lesser greater False"
  using assms unfolding steadfast_ground_to_yield_def by auto

lemma the_absence_of_misplaced_fear_permits_fear_on_an_appropriate_occasion:
  fixes occasion :: "'e"
    and feared fitting :: "'e \<Rightarrow> bool"
  assumes "feared occasion"
      "(\<forall> t. feared t \<longrightarrow> fitting t)"
  shows "((\<exists> t. fitting t \<and> feared t)) \<and> \<not> ((\<exists> t. feared t \<and> \<not> fitting t))"
  using assms by blast

lemma a_steadfast_person_can_refuse_moral_wrong_while_accepting_a_lesser_temporal_loss_to_avoid_greater_harm:
  fixes minorTemporal seriousTemporal wrongdoing :: "'e"
    and harm :: "'e \<Rightarrow> nat"
  assumes "harm minorTemporal < harm seriousTemporal"
      "harm seriousTemporal < harm wrongdoing"
  shows "harm minorTemporal < harm seriousTemporal \<and> \<not> harm wrongdoing < harm seriousTemporal"
  using assms by auto

lemma great_weight_alone_does_not_establish_the_cited_legal_ground_when_the_loss_is_considered_readily_remediable:
  fixes lossOfFame :: "'e"
    and grave readilyRemediable recognizedGround :: "'e \<Rightarrow> bool"
  assumes "grave lossOfFame \<and> readilyRemediable lossOfFame"
      "(\<forall> x. recognizedGround x \<longrightarrow> \<not> readilyRemediable x)"
  shows "grave lossOfFame \<and> \<not> recognizedGround lossOfFame"
  using assms by blast

lemma a_present_intention_to_give_and_a_later_appeal_for_restitution_can_both_be_true:
  fixes giver :: "'e"
    and intendsToGive intendsToAppeal presentLie :: "'e \<Rightarrow> bool"
  assumes "intendsToGive giver"
      "intendsToAppeal giver"
      "(\<forall> x. presentLie x \<longrightarrow> \<not> intendsToGive x)"
  shows "intendsToAppeal giver \<and> \<not> presentLie giver"
  using assms by blast

lemma the_baptismal_comparison_transfers_validity_only_if_intention_and_marital_consent_have_the_same_causal_role:
  fixes baptism marriage :: "'e"
    and validUnderFear sameRoleAsBaptism :: "'e \<Rightarrow> bool"
  assumes "validUnderFear baptism"
      "sameRoleAsBaptism marriage"
      "(\<forall> x. sameRoleAsBaptism x \<longrightarrow> validUnderFear baptism \<longrightarrow> validUnderFear x)"
  shows "validUnderFear marriage"
  using assms by blast

lemma mixed_choice_yields_a_marital_bond_only_if_some_voluntariness_always_suffices:
  fixes choice :: "'e"
    and voluntaryInSomeRespect sufficientForMarriage :: "'e \<Rightarrow> bool"
  assumes "voluntaryInSomeRespect choice"
      "(\<forall> x. voluntaryInSomeRespect x \<longrightarrow> sufficientForMarriage x)"
  shows "sufficientForMarriage choice"
  using assms by blast

lemma counsel_to_remain_establishes_an_existing_bond_only_if_the_counsel_has_no_prudential_basis_other_than_validity:
  fixes caseAtIssue :: "'e"
    and counseledToRemain validBond :: "'e \<Rightarrow> bool"
  assumes "counseledToRemain caseAtIssue"
      "(\<forall> x. counseledToRemain x \<longrightarrow> validBond x)"
  shows "validBond caseAtIssue"
  using assms by blast

lemma a_decretals_rule_for_joint_consent_excludes_an_agreement_when_grave_coercion_impairs_the_required_freedom:
  fixes union :: "'e"
    and graveCoercion freeMutualConsent trueMarriage :: "'e \<Rightarrow> bool"
  assumes "graveCoercion union"
      "(\<forall> x. graveCoercion x \<longrightarrow> \<not> freeMutualConsent x)"
      "(\<forall> x. trueMarriage x \<longrightarrow> freeMutualConsent x)"
  shows "\<not> trueMarriage union"
  using assms by blast

lemma the_sign_of_a_union_in_free_love_excludes_a_bond_imposed_contrary_to_that_freedom:
  fixes candidate :: "'e"
    and sacramentalSign freeUnion gravelyCoerced :: "'e \<Rightarrow> bool"
  assumes "gravelyCoerced candidate"
      "(\<forall> x. sacramentalSign x \<longrightarrow> freeUnion x)"
      "(\<forall> x. gravelyCoerced x \<longrightarrow> \<not> freeUnion x)"
  shows "\<not> sacramentalSign candidate"
  using assms by blast

lemma actual_inward_choice_can_be_presumed_under_grave_fear_while_its_force_for_a_perpetual_bond_is_rejected:
  fixes caseAtIssue :: "'e"
    and inwardAssent graveFear rescindable perpetual valid :: "'e \<Rightarrow> bool"
  assumes "inwardAssent caseAtIssue"
      "graveFear caseAtIssue"
      "(\<forall> x. graveFear x \<longrightarrow> rescindable x)"
      "(\<forall> x. rescindable x \<longrightarrow> \<not> perpetual x)"
      "(\<forall> x. valid x \<longrightarrow> perpetual x)"
  shows "inwardAssent caseAtIssue \<and> \<not> valid caseAtIssue"
  using assms by blast

lemma a_distinction_between_eliciting_an_act_and_efficiently_making_the_bond_breaks_the_baptismal_analogy:
  fixes baptismalIntention maritalConsent :: "'e"
    and elicitsAction efficientOfSacrament :: "'e \<Rightarrow> bool"
  assumes "elicitsAction baptismalIntention \<and> \<not> efficientOfSacrament baptismalIntention"
      "efficientOfSacrament maritalConsent"
  shows "((\<exists> x. elicitsAction x \<and> \<not> efficientOfSacrament x)) \<and> ((\<exists> x. efficientOfSacrament x))"
  using assms by blast

lemma a_mixed_choice_under_grave_fear_can_be_voluntary_in_a_respect_while_lacking_the_freedom_required_for_a_perpetual_bond:
  fixes choice :: "'e"
    and partlyVoluntary fullyVoluntary sufficientForMarriage :: "'e \<Rightarrow> bool"
  assumes "partlyVoluntary choice \<and> \<not> fullyVoluntary choice"
      "(\<forall> x. sufficientForMarriage x \<longrightarrow> fullyVoluntary x)"
  shows "partlyVoluntary choice \<and> \<not> sufficientForMarriage choice"
  using assms by blast

lemma the_absence_of_further_danger_removes_the_stated_occasion_for_counsel_and_leaves_no_fault_from_nonperformance_of_the_extorted_promise:
  fixes caseAtIssue :: "'e"
    and dangerFromDissolution counselToRemain faultForNonperformance willinglyPromised :: "'e \<Rightarrow> bool"
  assumes "\<not> dangerFromDissolution caseAtIssue \<and> \<not> willinglyPromised caseAtIssue"
      "(\<forall> x. counselToRemain x \<longrightarrow> dangerFromDissolution x)"
      "(\<forall> x. faultForNonperformance x \<longrightarrow> willinglyPromised x)"
  shows "\<not> counselToRemain caseAtIssue \<and> \<not> faultForNonperformance caseAtIssue"
  using assms by blast

end
