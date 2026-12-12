theory Fullness_In_An_Office_And_The_Witness_Of_The_Precursors
  imports Habitual_Disorder_Actual_Fault_And_The_Sword_Of_Simeon
begin

lemma johns_attribution_of_fullness_to_the_only_begotten_excludes_other_fullness_if_every_use_implies_his_unique_privilege:
  fixes christ mary :: "'p"
    and fullness :: "'p \<Rightarrow> bool"
  assumes "fullness christ"
    "\<forall> p q. fullness p \<longrightarrow> fullness q \<longrightarrow> p = q"
    "mary \<noteq> christ"
  shows "\<not> fullness mary"
  using assms by blast

lemma grace_received_by_all_from_christ_and_the_mothers_bearing_of_its_source_have_different_causal_roles:
  fixes mary christ :: "'p"
    and bears receives :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and recipient :: "'p \<Rightarrow> bool"
    and carriesSourceFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "bears mary christ"
    "\<forall> p. recipient p \<longrightarrow> receives p christ"
    "\<forall> m c p. bears m c \<longrightarrow> receives p c \<longrightarrow> carriesSourceFor m p"
  shows "\<forall> p. recipient p \<longrightarrow> receives p christ \<and> carriesSourceFor mary p"
  using assms by blast

lemma a_later_increase_disproves_earlier_fullness_if_the_sense_of_perfection_in_question_precludes_any_later_addition:
  fixes sanctification conception :: "'s"
    and complete :: "'s \<Rightarrow> bool"
    and increases :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "increases sanctification conception"
    "\<forall> s t. complete s \<longrightarrow> \<not> increases s t"
  shows "\<not> complete sanctification"
  using assms by blast

lemma perfection_of_disposition_can_precede_perfection_of_presence_and_of_fruition_in_three_distinct_stages:
  fixes initial conception glory :: "'s"
    and prepared confirmed enjoys :: "'s \<Rightarrow> bool"
  assumes "prepared initial \<and> \<not> confirmed initial"
    "confirmed conception \<and> \<not> enjoys conception"
    "enjoys glory"
    "\<forall> s. enjoys s \<longrightarrow> confirmed s"
  shows "(prepared initial \<and> confirmed conception \<and> enjoys glory) \<and> initial \<noteq> conception \<and> conception \<noteq> glory \<and> initial \<noteq> glory"
  using assms by metis

lemma the_objection_from_gifts_never_used_requires_that_the_only_use_of_wisdom_be_public_teaching:
  fixes mary :: "'p"
    and wisdom usesWisdom teaches :: "'p \<Rightarrow> bool"
  assumes "\<not> teaches mary"
    "\<forall> p. wisdom p \<longrightarrow> usesWisdom p"
    "\<forall> p. usesWisdom p \<longrightarrow> teaches p"
  shows "\<not> wisdom mary"
  using assms by blast

lemma pondering_the_words_provides_a_use_of_wisdom_and_the_magnificat_a_use_of_prophecy_in_aquinass_reading_of_luke:
  fixes mary :: "'p"
    and ponders sings contemplates prophesies publiclyTeaches :: "'p \<Rightarrow> bool"
  assumes "ponders mary \<and> sings mary"
    "\<forall> p. ponders p \<longrightarrow> contemplates p"
    "\<forall> p. sings p \<longrightarrow> prophesies p"
    "\<not> publiclyTeaches mary"
  shows "(contemplates mary \<and> prophesies mary) \<and> \<not> (\<forall> p. contemplates p \<longrightarrow> publiclyTeaches p)"
  using assms by blast

lemma the_greeting_in_luke_and_the_assumption_sermons_comparison_support_a_fullness_beyond_the_partial_gifts_in_the_comparison:
  fixes mary other :: "'p"
    and greeted hasFullness receivesByParts :: "'p \<Rightarrow> bool"
  assumes "greeted mary"
    "\<forall> p. greeted p \<longrightarrow> hasFullness p"
    "receivesByParts other"
    "\<forall> p. receivesByParts p \<longrightarrow> \<not> hasFullness p"
  shows "(hasFullness mary \<and> \<not> hasFullness other) \<and> mary \<noteq> other"
  using assms by blast

lemma unique_motherhood_excludes_other_prenatal_sanctifications_only_if_the_gift_has_no_other_end:
  fixes mary :: "'p"
    and prenatal mother :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. mother p \<longrightarrow> p = mary"
    "\<forall> p. prenatal p \<longrightarrow> mother p"
  shows "\<forall> p. prenatal p \<longrightarrow> p = mary"
  using assms by blast

lemma a_more_comprehensive_protection_in_the_mother_does_not_exclude_a_prenatal_grace_in_the_precursor:
  fixes mary precursor :: "'p"
    and chosen fitting actual mortal prenatal :: "'p \<Rightarrow> bool"
  assumes "chosen mary"
    "\<forall> p. chosen p \<longrightarrow> fitting p"
    "\<forall> p. fitting p \<longrightarrow> \<not> actual p"
    "\<forall> p. mortal p \<longrightarrow> actual p"
    "prenatal precursor \<and> \<not> mortal precursor"
    "precursor \<noteq> mary"
  shows "(\<not> actual mary \<and> \<not> mortal mary) \<and> (prenatal precursor \<and> \<not> mortal precursor) \<and> \<not> (\<forall> p. prenatal p \<longrightarrow> p = mary)"
proof -
  note mother = the_preparation_for_divine_motherhood_excludes_actual_fault_in_the_proposed_account[where mary=mary and chosenMother=chosen and fittinglyPrepared=fitting and commitsActualFault=actual, OF assms(1,2,3)]
  from mother assms(4,5,6) show ?thesis by blast
qed

lemma the_absence_of_a_report_for_ancestors_or_apostles_weighs_against_the_prophets_only_on_an_unqualified_scale_of_nearness:
  fixes other prophet :: "'p"
    and closer :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and receives :: "'p \<Rightarrow> bool"
  assumes "closer other prophet"
    "\<not> receives other"
    "\<forall> p q. closer p q \<longrightarrow> receives q \<longrightarrow> receives p"
  shows "\<not> receives prophet"
  using assms by blast

lemma the_forerunners_preeminence_in_figuring_sanctification_can_coexist_with_another_persons_closer_historical_relation:
  fixes other prophet :: "'p"
    and historical typological :: "'r"
    and closer :: "'r \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "closer historical other prophet"
    "closer typological prophet other"
    "\<forall> r p q. closer r p q \<longrightarrow> \<not> closer r q p"
  shows "(closer historical other prophet \<and> closer typological prophet other) \<and> historical \<noteq> typological"
  using assms by metis

lemma jobs_testimony_would_equal_the_two_prophetic_witnesses_if_every_birth_text_had_equal_force_for_infusion:
  fixes job prophet :: "'w"
    and requiresInfusion :: "'w \<Rightarrow> bool"
  assumes "\<not> requiresInfusion job"
    "requiresInfusion prophet \<longleftrightarrow> requiresInfusion job"
  shows "\<not> requiresInfusion prophet"
  using assms by blast

lemma jobs_mention_of_compassion_from_the_womb_can_be_satisfied_by_a_natural_inclination_to_the_act:
  fixes childhood :: "'c"
    and natural tendsToAid satisfiesText infused :: "'c \<Rightarrow> bool"
  assumes "natural childhood"
    "\<forall> c. natural c \<longrightarrow> tendsToAid c"
    "\<forall> c. tendsToAid c \<longrightarrow> satisfiesText c"
    "\<not> infused childhood"
  shows "(satisfiesText childhood \<and> \<not> infused childhood) \<and> \<not> (\<forall> c. satisfiesText c \<longrightarrow> infused c)"
  using assms by blast

lemma the_prophecies_distinguish_jeremiahs_express_sanctification_and_johns_promised_fullness_of_the_spirit:
  fixes jeremiah john :: "'p"
    and expresslySanctified promisedSpirit prenatalGrace :: "'p \<Rightarrow> bool"
  assumes "expresslySanctified jeremiah"
    "promisedSpirit john"
    "\<forall> p. expresslySanctified p \<longrightarrow> prenatalGrace p"
    "\<forall> p. promisedSpirit p \<longrightarrow> prenatalGrace p"
  shows "(expresslySanctified jeremiah \<and> prenatalGrace jeremiah) \<and> (promisedSpirit john \<and> prenatalGrace john)"
  using assms by blast

end
