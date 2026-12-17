theory Bodily_Integrity_Correction_And_Household_Authority_Disputed
  imports Intended_Effects_Nonretaliation_And_Due_Care_Disputed Justice_And_Bodily_Goods
begin

lemma the_objection_from_damascene_treats_a_loss_of_bodily_integrity_as_contrary_to_the_individuals_natural_good:
  fixes healthy supportsWhole mayInjurePurposelessly :: "'b \<Rightarrow> bool"
    and memberPart :: "'b"
  assumes "healthy memberPart"
    "\<forall> b. healthy b \<longrightarrow> supportsWhole b"
    "\<forall> b. supportsWhole b \<longrightarrow> \<not> mayInjurePurposelessly b"
  shows "\<not> mayInjurePurposelessly memberPart"
  using assms by (rule the_usual_good_of_a_part_is_measured_in_relation_to_bodily_integrity)

lemma the_analogy_between_whole_life_and_a_bodily_part_requires_transfer_of_an_authority_condition:
  fixes concernsPart analogousToWhole requiresPublicOffice :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "concernsPart deed"
    "\<forall> a. concernsPart a \<longrightarrow> analogousToWhole a"
    "\<forall> a. analogousToWhole a \<longrightarrow> requiresPublicOffice a"
  shows "requiresPublicOffice deed"
  using assms by blast

lemma the_nicene_objection_rules_out_a_harmful_ascetical_means_even_when_the_professed_end_is_spiritual:
  fixes spiritualPurpose forbiddenInCanon allowed :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "spiritualPurpose deed"
    "forbiddenInCanon deed"
    "\<forall> a. forbiddenInCanon a \<longrightarrow> \<not> allowed a"
  shows "spiritualPurpose deed \<and> \<not> allowed deed"
  using assms by blast

lemma the_citation_of_an_exodus_judicial_formula_does_not_itself_supply_authority_outside_the_cited_legal_order:
  fixes currentlyMosaic newlyEnacted currentlyBinding :: "'p \<Rightarrow> bool"
    and precept :: "'p"
  assumes "\<not> currentlyMosaic precept"
    "newlyEnacted precept"
    "\<forall> p. newlyEnacted p \<longrightarrow> currentlyBinding p"
  shows "currentlyBinding precept \<and> \<not> currentlyMosaic precept"
  using assms by (rule particular_judicial_content_can_be_reenacted_under_new_authority)

lemma an_evaluation_relative_to_a_part_does_not_deduce_the_same_evaluation_in_the_wider_order:
  fixes againstParticular consistentWithWhole :: "'e \<Rightarrow> bool"
    and naturalChange :: "'e"
  assumes "againstParticular naturalChange"
    "consistentWithWhole naturalChange"
  shows "\<not> (\<forall> e. againstParticular e \<longrightarrow> \<not> consistentWithWhole e)"
  using assms by blast

lemma the_preservation_of_the_person_is_a_different_end_from_the_function_of_one_member:
  fixes orderedTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and memberGood personalLife :: "'g"
  assumes "orderedTo memberGood personalLife"
    "\<not> orderedTo personalLife memberGood"
  shows "memberGood \<noteq> personalLife"
  using assms by metis

lemma chrysostoms_reading_of_matthew_nineteen_directs_ascetic_attention_to_intentions_and_rules_out_needless_bodily_injury:
  fixes saferMeansAvailable bodilyInjuryNecessary :: "'a \<Rightarrow> bool"
    and moralTask :: "'a"
  assumes "saferMeansAvailable moralTask"
    "\<forall> a. bodilyInjuryNecessary a \<longrightarrow> \<not> saferMeansAvailable a"
  shows "\<not> bodilyInjuryNecessary moralTask"
  using assms by blast

lemma ephesians_prohibits_a_form_of_household_conduct_that_unjustly_provokes_anger:
  fixes unjustlyProvokesAnger contraryToEphesians :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "unjustlyProvokesAnger conduct"
    "\<forall> a. unjustlyProvokesAnger a \<longrightarrow> contraryToEphesians a"
  shows "contraryToEphesians conduct"
  using assms by blast

lemma an_authority_limited_to_admonition_would_not_under_that_title_include_coercive_action:
  fixes inOffice admonition coercive :: "'a \<Rightarrow> bool"
    and proposedAct :: "'a"
  assumes "\<forall> a. inOffice a \<longrightarrow> admonition a"
    "\<forall> a. admonition a \<longrightarrow> \<not> coercive a"
    "coercive proposedAct"
  shows "\<not> inOffice proposedAct"
  using assms by blast

lemma the_general_duty_to_give_spiritual_instruction_does_not_make_private_jurisdiction_universal:
  fixes mayOfferInstruction holdsCoerciveOffice :: "'p \<Rightarrow> bool"
    and volunteer :: "'p"
  assumes "mayOfferInstruction volunteer"
    "\<not> holdsCoerciveOffice volunteer"
  shows "\<not> (\<forall> p. mayOfferInstruction p \<longrightarrow> holdsCoerciveOffice p)"
  using assms by blast

lemma the_contrarys_proverbs_about_discipline_and_its_sirach_citation_presuppose_a_historical_household_setting:
  fixes historicalCitation unrestrictedAuthority :: "'t \<Rightarrow> bool"
    and householdText :: "'t"
  assumes "historicalCitation householdText"
    "\<not> unrestrictedAuthority householdText"
  shows "\<not> (\<forall> t. historicalCitation t \<longrightarrow> unrestrictedAuthority t)"
  using assms by blast

lemma the_reply_to_ephesians_allows_mercy_to_reduce_a_threatened_penalty:
  fixes announced remitted imposedInFull :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "announced caseInPoint"
    "remitted caseInPoint"
    "\<forall> c. remitted c \<longrightarrow> \<not> imposedInFull c"
  shows "announced caseInPoint \<and> \<not> imposedInFull caseInPoint"
  using assms by blast

lemma the_reply_distinguishes_historical_household_office_from_public_jurisdiction_and_denies_it_unrestricted_scope:
  fixes directsHousehold hasFullPublicJurisdiction :: "'p \<Rightarrow> bool"
    and householder :: "'p"
  assumes "directsHousehold householder"
    "\<not> hasFullPublicJurisdiction householder"
  shows "\<not> (\<forall> p. directsHousehold p \<longrightarrow> hasFullPublicJurisdiction p)"
  using assms by blast

lemma voluntary_instruction_is_open_to_those_without_the_specific_office_discussed_in_the_reply:
  fixes mayOfferTeaching mayBindLearner holdsCharge :: "'p \<Rightarrow> bool"
    and teacher :: "'p"
  assumes "mayOfferTeaching teacher"
    "\<not> holdsCharge teacher"
    "\<forall> p. mayBindLearner p \<longrightarrow> holdsCharge p"
  shows "mayOfferTeaching teacher \<and> \<not> mayBindLearner teacher"
  using assms by blast

end
