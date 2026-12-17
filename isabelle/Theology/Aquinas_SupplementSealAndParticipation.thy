theory Aquinas_SupplementSealAndParticipation
  imports Aquinas_SupplementForgottenFaults
begin

lemma an_argument_from_charity_to_disclosure_requires_the_absence_of_any_nonrevealing_remedy:
  fixes caseOfDanger :: "'e"
    and dutyOfCare noAlternative requiresDisclosure :: "'e \<Rightarrow> bool"
  assumes "dutyOfCare caseOfDanger"
      "noAlternative caseOfDanger"
      "(\<forall> x. dutyOfCare x \<longrightarrow> noAlternative x \<longrightarrow> requiresDisclosure x)"
  shows "requiresDisclosure caseOfDanger"
  using assms by blast

lemma a_later_ecclesial_command_could_release_the_duty_only_if_the_duty_were_merely_ecclesiastical:
  fixes obligation :: "'e"
    and purelyEcclesial contraryOrder couldBeLifted :: "'e \<Rightarrow> bool"
  assumes "purelyEcclesial obligation"
      "contraryOrder obligation"
      "(\<forall> x. purelyEcclesial x \<longrightarrow> contraryOrder x \<longrightarrow> couldBeLifted x)"
  shows "couldBeLifted obligation"
  using assms by blast

lemma a_conflict_of_witness_and_confessor_would_require_the_two_capacities_to_share_the_same_evidence:
  fixes fact :: "'e"
    and knownAsConfessor knownAsWitness mustTestify :: "'e \<Rightarrow> bool"
  assumes "knownAsConfessor fact"
      "(\<forall> f. knownAsConfessor f \<longrightarrow> knownAsWitness f)"
      "(\<forall> f. knownAsWitness f \<longrightarrow> mustTestify f)"
  shows "mustTestify fact"
  using assms by blast

lemma an_objection_to_appointment_would_disclose_a_confession_only_if_the_ground_were_uniquely_identifiable:
  fixes opposition :: "'e"
    and objectsToPromotion impliesKnownFault revealsConfession :: "'e \<Rightarrow> bool"
  assumes "objectsToPromotion opposition"
      "(\<forall> x. objectsToPromotion x \<longrightarrow> impliesKnownFault x)"
      "(\<forall> x. impliesKnownFault x \<longrightarrow> revealsConfession x)"
  shows "revealsConfession opposition"
  using assms by blast

lemma an_indirect_sign_disclosing_the_penitent_falls_under_the_decretals_nonbetrayal_rule:
  fixes gesture :: "'e"
    and identifiesPenitent permitted :: "'e \<Rightarrow> bool"
  assumes "identifiesPenitent gesture"
      "(\<forall> x. identifiesPenitent x \<longrightarrow> \<not> permitted x)"
  shows "\<not> permitted gesture"
  using assms by blast

lemma the_ministers_conformity_to_divine_covering_of_fault_supports_concealment:
  fixes fault :: "'e"
    and coveredByGod ministerShouldCover :: "'e \<Rightarrow> bool"
  assumes "coveredByGod fault"
      "(\<forall> x. coveredByGod x \<longrightarrow> ministerShouldCover x)"
  shows "ministerShouldCover fault"
  using assms by blast

lemma lack_of_a_purpose_of_amendment_can_block_fruit_without_removing_the_duty_of_secrecy:
  fixes hearing :: "'e"
    and sacramentalHearing purposeOfAmendment owesSecrecy :: "'e \<Rightarrow> bool"
  assumes "sacramentalHearing hearing"
      "\<not> purposeOfAmendment hearing"
      "(\<forall> x. sacramentalHearing x \<longrightarrow> owesSecrecy x)"
  shows "owesSecrecy hearing \<and> \<not> purposeOfAmendment hearing"
  using assms by blast

lemma an_order_limited_to_a_human_forum_cannot_compel_disclosure_of_knowledge_acquired_only_in_the_confessional_capacity:
  fixes fact :: "'e"
    and independentlyKnown withinScopeOfOrder :: "'e \<Rightarrow> bool"
  assumes "\<not> independentlyKnown fact"
      "(\<forall> f. withinScopeOfOrder f \<longrightarrow> independentlyKnown f)"
  shows "\<not> withinScopeOfOrder fact"
  using assms by blast

lemma the_internal_and_external_forums_impose_obligations_relative_to_how_the_fact_was_received:
  fixes matter :: "'e"
    and entrustedInConfession receivedExternally mustUseAsExternalEvidence :: "'e \<Rightarrow> bool"
  assumes "entrustedInConfession matter"
      "\<not> receivedExternally matter"
      "(\<forall> f. mustUseAsExternalEvidence f \<longrightarrow> receivedExternally f)"
  shows "entrustedInConfession matter \<and> \<not> mustUseAsExternalEvidence matter"
  using assms by blast

lemma opposition_to_an_appointment_does_not_uniquely_identify_a_criminal_ground:
  fixes immature :: "'e"
    and unfitForPromotion knownCrime :: "'e \<Rightarrow> bool"
  assumes "unfitForPromotion immature"
      "\<not> knownCrime immature"
  shows "\<not> ((\<forall> x. unfitForPromotion x \<longrightarrow> knownCrime x))"
  using assms by blast

lemma extending_the_direct_seal_to_every_detail_of_an_encounter_needs_a_common_status_for_all_its_contents:
  fixes incidentalDetail :: "'e"
    and mentionedInHearing directObjectOfSeal :: "'e \<Rightarrow> bool"
  assumes "mentionedInHearing incidentalDetail"
      "(\<forall> x. mentionedInHearing x \<longrightarrow> directObjectOfSeal x)"
  shows "directObjectOfSeal incidentalDetail"
  using assms by blast

lemma a_promise_to_keep_a_secret_as_if_sealed_would_confer_the_seal_only_if_the_form_of_promising_were_sufficient:
  fixes confidence :: "'e"
    and promisedAsSealed sacramentallySealed :: "'e \<Rightarrow> bool"
  assumes "promisedAsSealed confidence"
      "(\<forall> x. promisedAsSealed x \<longrightarrow> sacramentallySealed x)"
  shows "sacramentallySealed confidence"
  using assms by blast

lemma what_is_directly_under_a_sacramental_seal_must_fall_within_its_sacramental_object:
  fixes unrelatedMatter :: "'e"
    and belongsToSacramentalObject directlySealed :: "'e \<Rightarrow> bool"
  assumes "\<not> belongsToSacramentalObject unrelatedMatter"
      "(\<forall> x. directlySealed x \<longrightarrow> belongsToSacramentalObject x)"
  shows "\<not> directlySealed unrelatedMatter"
  using assms by blast

lemma a_duty_from_private_promise_can_exist_without_a_sacramental_seal:
  fixes confidence :: "'e"
    and acceptedUnderPromise owesSilence sacramentallySealed :: "'e \<Rightarrow> bool"
  assumes "acceptedUnderPromise confidence"
      "(\<forall> x. acceptedUnderPromise x \<longrightarrow> owesSilence x)"
      "\<not> sacramentallySealed confidence"
  shows "owesSilence confidence \<and> \<not> sacramentallySealed confidence"
  using assms by blast

lemma an_interpreter_can_be_bound_to_silence_without_being_ordained:
  fixes interpreter :: "'e"
    and hearsForTranslation priest owesSilence :: "'e \<Rightarrow> bool"
  assumes "hearsForTranslation interpreter"
      "\<not> priest interpreter"
      "(\<forall> x. hearsForTranslation x \<longrightarrow> owesSilence x)"
  shows "(\<exists> x. owesSilence x \<and> \<not> priest x)"
  using assms by blast

lemma a_lay_hearer_in_necessity_can_receive_a_confidence_that_requires_silence:
  fixes layHearer :: "'e"
    and hearsInNecessity boundToKeep :: "'e \<Rightarrow> bool"
  assumes "hearsInNecessity layHearer"
      "(\<forall> x. hearsInNecessity x \<longrightarrow> boundToKeep x)"
  shows "boundToKeep layHearer"
  using assms by blast

lemma an_impostors_lack_of_office_does_not_justify_betrayal_of_what_was_received:
  fixes impostor :: "'e"
    and holdsOffice acceptedUnderAppearance mayBetray :: "'e \<Rightarrow> bool"
  assumes "\<not> holdsOffice impostor"
      "acceptedUnderAppearance impostor"
      "(\<forall> x. acceptedUnderAppearance x \<longrightarrow> \<not> mayBetray x)"
  shows "\<not> holdsOffice impostor \<and> \<not> mayBetray impostor"
  using assms by blast

lemma the_seal_in_its_strict_ministerial_sense_implies_priestly_office:
  fixes holdsStrictSeal ministerOfPenance priest :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. holdsStrictSeal x \<longrightarrow> ministerOfPenance x)"
      "(\<forall> x. ministerOfPenance x \<longrightarrow> priest x)"
  shows "(\<forall> x. holdsStrictSeal x \<longrightarrow> priest x)"
  using assms by blast

lemma the_authority_to_know_as_sacramental_minister_is_restricted_to_the_appropriate_office:
  fixes actsAsDivineMinisterForHearing priest :: "'e \<Rightarrow> bool"
    and listener :: "'e"
  assumes "actsAsDivineMinisterForHearing listener"
      "(\<forall> x. actsAsDivineMinisterForHearing x \<longrightarrow> priest x)"
  shows "priest listener"
  using assms by blast

end
