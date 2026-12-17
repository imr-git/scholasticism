theory Grounds_Of_Consecration_And_The_Ends_Of_Correction_Disputed
  imports The_Object_Of_Dishonor_And_The_Specification_Of_A_Sacred_Wrong_Disputed
begin

lemma the_objection_from_material_variation_turns_on_an_identical_ground_of_sanctity:
  fixes ground :: "'o \<Rightarrow> 'k"
    and species :: "'o \<Rightarrow> 's"
    and first second :: "'o"
  assumes "ground first = ground second"
    "\<forall> a c. ground a = ground c \<longrightarrow> species a = species c"
  shows "species first = species second"
  using assms by blast

lemma the_claim_of_contradictory_specific_differences_requires_a_single_criterion_of_identity:
  fixes material :: "'a \<Rightarrow> 'k"
    and religious :: "'a \<Rightarrow> 's"
    and first second :: "'a"
  assumes "material first \<noteq> material second"
    "\<forall> a c. religious a = religious c \<longrightarrow> material a = material c"
  shows "religious first \<noteq> religious second"
  using assms by blast

lemma the_inference_from_every_fault_of_a_consecrated_person_to_sacrilege_requires_an_extra_object_premise:
  fixes sinOfConsecrated harmsAgent opposesConsecration :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sinOfConsecrated a \<longrightarrow> harmsAgent a"
    "\<forall> a. harmsAgent a \<longrightarrow> opposesConsecration a"
  shows "\<forall> a. sinOfConsecrated a \<longrightarrow> opposesConsecration a"
  using assms by blast

lemma the_contrary_classifies_the_act_through_its_object_under_the_relevant_description:
  fixes objectOf :: "'a \<Rightarrow> 'o"
    and kindOfSanctity :: "'o \<Rightarrow> 'k"
    and wrongSpecies :: "'a \<Rightarrow> 's"
    and act other :: "'a"
  assumes "kindOfSanctity (objectOf act) \<noteq> kindOfSanctity (objectOf other)"
    "\<forall> a c. wrongSpecies a = wrongSpecies c \<longrightarrow> kindOfSanctity (objectOf a) = kindOfSanctity (objectOf c)"
  shows "wrongSpecies act \<noteq> wrongSpecies other"
  using assms by blast

lemma places_and_persons_can_be_consecrated_on_different_grounds:
  fixes ground :: "'o \<Rightarrow> 'k"
    and sacred :: "'o \<Rightarrow> bool"
    and person place :: "'o"
  assumes "sacred person"
    "sacred place"
    "ground person \<noteq> ground place"
  shows "\<not> (\<forall> a c. sacred a \<longrightarrow> sacred c \<longrightarrow> ground a = ground c)"
  using assms by blast

lemma agreement_in_kind_under_one_description_is_compatible_with_difference_under_another:
  fixes species :: "'a \<Rightarrow> 's"
    and color :: "'a \<Rightarrow> 'c"
    and socrates plato :: "'a"
  assumes "species socrates = species plato"
    "color socrates \<noteq> color plato"
  shows "\<not> (\<forall> a b. species a = species b \<longrightarrow> color a = color b)"
  using assms by blast

lemma the_condition_that_the_agent_is_consecrated_is_weaker_than_direct_opposition_to_that_consecration:
  fixes byConsecrated directlyOpposes formalSacrilege :: "'a \<Rightarrow> bool"
    and incidental :: "'a"
  assumes "byConsecrated incidental"
    "\<not> directlyOpposes incidental"
    "\<forall> a. formalSacrilege a \<longrightarrow> directlyOpposes a"
  shows "byConsecrated incidental \<and> \<not> formalSacrilege incidental"
  using assms by blast

lemma the_first_penalty_objection_treats_a_civil_practice_as_excluding_every_monetary_penalty:
  fixes criminal pecuniary :: "'a \<Rightarrow> bool"
    and caseOfSacrilege :: "'a"
  assumes "criminal caseOfSacrilege"
    "\<forall> a. criminal a \<longrightarrow> \<not> pecuniary a"
  shows "\<not> pecuniary caseOfSacrilege"
  using assms by blast

lemma the_appeal_to_nahum_excludes_a_fine_only_under_a_reading_that_prohibits_a_second_response:
  fixes ecclesialResponse additionalFine :: "'a \<Rightarrow> bool"
    and offense :: "'a"
  assumes "ecclesialResponse offense"
    "\<forall> a. \<not> (ecclesialResponse a \<and> additionalFine a)"
  shows "\<not> additionalFine offense"
  using assms by blast

lemma the_charge_of_avarice_requires_a_link_between_exacting_money_and_the_motive_of_gain:
  fixes levy occasionForAvarice incompatibleWithPaul :: "'a \<Rightarrow> bool"
    and charge :: "'a"
  assumes "levy charge"
    "\<forall> a. levy a \<longrightarrow> occasionForAvarice a"
    "\<forall> a. occasionForAvarice a \<longrightarrow> incompatibleWithPaul a"
  shows "incompatibleWithPaul charge"
  using assms by blast

lemma the_cited_medieval_canon_is_an_instance_of_a_financial_penalty_for_sacrilege:
  fixes concernsSacrilege statesFinancialPenalty :: "'r \<Rightarrow> bool"
    and canon :: "'r"
  assumes "concernsSacrilege canon"
    "statesFinancialPenalty canon"
  shows "\<not> (\<forall> r. concernsSacrilege r \<longrightarrow> \<not> statesFinancialPenalty r)"
  using assms by blast

lemma the_reply_distinguishes_the_authority_and_kind_of_the_civil_and_ecclesial_responses:
  fixes usesResponse :: "'a \<Rightarrow> 's \<Rightarrow> bool"
    and church civil :: "'a"
    and historicalCivilSanction :: "'s"
  assumes "usesResponse civil historicalCivilSanction"
    "\<not> usesResponse church historicalCivilSanction"
  shows "church \<noteq> civil"
  using assms by blast

lemma correspondence_to_an_offense_and_a_corrective_effect_need_not_belong_to_the_same_response:
  fixes correspondsToOffense valuedByOffender detersThroughLoss :: "'a \<Rightarrow> bool"
    and exclusion :: "'a"
  assumes "correspondsToOffense exclusion"
    "\<not> valuedByOffender exclusion"
    "\<forall> a. detersThroughLoss a \<longrightarrow> valuedByOffender a"
  shows "\<exists> a. correspondsToOffense a \<and> \<not> detersThroughLoss a"
  by (rule a_corresponding_sanction_can_lack_a_deterrent_effect[where valuedByOffender=valuedByOffender and exclusion=exclusion]) (use assms in auto)+

lemma a_payment_for_correction_and_one_taken_without_reason_have_different_grounds:
  fixes financial reasonablePurpose :: "'a \<Rightarrow> bool"
    and corrective arbitrary :: "'a"
  assumes "financial corrective"
    "financial arbitrary"
    "reasonablePurpose corrective"
    "\<not> reasonablePurpose arbitrary"
  shows "\<not> (\<forall> a c. financial a \<longrightarrow> financial c \<longrightarrow> (reasonablePurpose a \<longleftrightarrow> reasonablePurpose c))"
  using assms by blast

end
