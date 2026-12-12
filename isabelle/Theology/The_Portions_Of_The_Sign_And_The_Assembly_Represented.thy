theory The_Portions_Of_The_Sign_And_The_Assembly_Represented
  imports Gesture_Memory_And_The_Counting_Of_Signs
begin

lemma the_pauline_rejection_of_a_divided_christ_excludes_the_fraction_only_if_the_sign_and_christ_are_divided_together:
  fixes sign christ :: "'e"
    and broken :: "'e \<Rightarrow> bool"
  assumes "\<not> broken christ"
    "broken sign \<longrightarrow> broken christ"
  shows "\<not> broken sign"
  using assms by blast

lemma the_fraction_can_signify_division_and_distribution_without_dividing_christ_in_the_celebration:
  fixes sign christ :: "'e"
    and broken representsDistribution :: "'e \<Rightarrow> bool"
  assumes "broken sign"
    "\<not> broken christ"
    "representsDistribution sign"
  shows "(sign \<noteq> christ \<and> representsDistribution sign) \<and> \<not> (\<forall> x. representsDistribution x \<longrightarrow> broken christ)"
proof -
  have h: "sign \<noteq> christ" by (rule a_fraction_of_the_dimensive_species_does_not_entail_a_fracture_of_christ[where species=sign and body=christ and fractured=broken, OF assms(1,2)])
  from h assms(2,3) show ?thesis by blast
qed

lemma a_count_of_five_wounds_would_require_five_portions_if_numerical_correspondence_fixed_the_division_of_the_sign:
  fixes wounds portions :: "nat"
  assumes "wounds = 5"
    "portions = 3"
  shows "\<not> (wounds = portions)"
  using assms by simp

lemma the_three_figural_descriptions_of_the_portions_distinguish_communicants_states_while_having_one_body_as_the_sacramental_referent:
  fixes dipped eaten reserved :: "'p"
    and meaning :: "'p \<Rightarrow> 's"
    and risen living buried :: "'s"
    and referent :: "'p \<Rightarrow> 'b"
    and christ :: "'b"
  assumes "meaning dipped = risen"
    "meaning eaten = living"
    "meaning reserved = buried"
    "risen \<noteq> living"
    "\<forall> p. referent p = christ"
  shows "(meaning dipped \<noteq> meaning eaten \<and> referent dipped = referent eaten) \<and> (meaning reserved = buried \<and> referent reserved = christ)"
  by (rule distinct_portions_can_have_distinct_figural_significations_while_each_has_the_whole_christ_as_its_referent[where dipped=dipped and received=eaten and remaining=reserved and meaning=meaning and risen=risen and pilgrim=living and buried=buried and referent=referent and christ=christ, OF assms(1-5)])

lemma separate_consecration_would_exclude_mingling_afterwards_if_initial_separation_had_to_be_perpetuated_in_every_subsequent_action:
  fixes rite :: "'r"
    and distinctAtConsecration mingledBeforeReceiving :: "'r \<Rightarrow> bool"
  assumes "distinctAtConsecration rite"
    "\<forall> r. distinctAtConsecration r \<longrightarrow> \<not> mingledBeforeReceiving r"
  shows "\<not> mingledBeforeReceiving rite"
  using assms by blast

lemma the_dipped_bread_given_to_judas_supplies_no_example_of_administering_the_sacrament_to_the_assembly_in_that_form:
  fixes meal morsel :: "'e"
    and receivesBody dipped :: "'e \<Rightarrow> bool"
  assumes "receivesBody meal"
    "dipped morsel"
    "\<not> receivesBody morsel"
  shows "meal \<noteq> morsel \<and> (\<exists> e. dipped e \<and> \<not> receivesBody e) \<and> \<not> (\<forall> e. dipped e \<longrightarrow> receivesBody e)"
  by (rule judass_earlier_reception_with_the_disciples_and_the_later_dipped_morsel_are_two_distinct_occasions[where supper=meal and morsel=morsel and receivesBody=receivesBody and dipped=dipped, OF assms(1-3)])

lemma an_argument_against_the_later_wine_from_the_absence_of_added_food_requires_parity_of_the_two_additions:
  fixes food wine :: "'r"
    and anotherNourishment permitted :: "'r \<Rightarrow> bool"
  assumes "anotherNourishment food \<and> \<not> permitted food"
    "anotherNourishment wine"
    "\<forall> a b. anotherNourishment a \<longrightarrow> anotherNourishment b \<longrightarrow> (permitted a \<longleftrightarrow> permitted b)"
  shows "\<not> permitted wine"
  using assms by blast

lemma liquid_used_for_ablution_has_a_reason_distinct_from_further_nourishment_and_can_be_withheld_when_another_celebration_is_due:
  fixes ordinary secondMass :: "'o"
    and aidsCleansing laterCelebration takesAblution :: "'o \<Rightarrow> bool"
  assumes "aidsCleansing ordinary \<and> aidsCleansing secondMass"
    "\<not> laterCelebration ordinary \<and> laterCelebration secondMass"
    "\<forall> t. aidsCleansing t \<longrightarrow> \<not> laterCelebration t \<longrightarrow> takesAblution t"
    "\<forall> t. laterCelebration t \<longrightarrow> \<not> takesAblution t"
  shows "(takesAblution ordinary \<and> \<not> takesAblution secondMass) \<and> \<not> (\<forall> t. aidsCleansing t \<longrightarrow> takesAblution t)"
  using assms by blast

lemma the_rule_about_the_paschal_lamb_prohibits_eucharistic_reservation_only_if_its_deadline_is_transferred_to_the_fulfillment:
  fixes morning :: "'d"
    and lambReserved hostReserved :: "'d \<Rightarrow> bool"
  assumes "\<not> lambReserved morning"
    "\<forall> d. hostReserved d \<longrightarrow> lambReserved d"
  shows "\<not> hostReserved morning"
  using assms by blast

lemma reservation_for_a_sick_person_has_a_different_object_from_leaving_the_portion_of_the_current_communion_until_tomorrow:
  fixes morning :: "'d"
    and speciesRemain effective lambKept reservedForSick presentMealLeft :: "'d \<Rightarrow> bool"
  assumes "speciesRemain morning"
    "\<forall> d. speciesRemain d \<longrightarrow> effective d"
    "\<not> lambKept morning"
    "reservedForSick morning"
    "\<not> presentMealLeft morning"
  shows "(effective morning \<and> reservedForSick morning \<and> \<not> presentMealLeft morning) \<and> \<not> (\<forall> d. effective d \<longrightarrow> lambKept d)"
proof -
  have h: "effective morning \<and> \<not> (\<forall>d. effective d \<longrightarrow> lambKept d)" by (rule reservation_until_the_next_day_distinguishes_the_duration_of_the_gift_from_the_time_limit_of_its_figure[where morning=morning and speciesRemain=speciesRemain and blessingEffective=effective and lambKept=lambKept, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

lemma an_address_in_the_plural_seems_inappropriate_to_one_listener_if_its_number_counts_only_persons_physically_present:
  fixes privateRite :: "'c"
    and oneRespondent pluralAddress acceptable :: "'c \<Rightarrow> bool"
  assumes "oneRespondent privateRite"
    "pluralAddress privateRite"
    "\<forall> c. oneRespondent c \<longrightarrow> pluralAddress c \<longrightarrow> \<not> acceptable c"
  shows "\<not> acceptable privateRite"
  using assms by blast

lemma one_respondent_can_speak_for_a_plural_assembly_so_the_grammatical_number_need_not_count_the_immediate_respondents:
  fixes privateRite :: "'c"
    and oneRespondent representsPeople pluralFitting :: "'c \<Rightarrow> bool"
  assumes "oneRespondent privateRite"
    "representsPeople privateRite"
    "\<forall> c. representsPeople c \<longrightarrow> pluralFitting c"
  shows "(oneRespondent privateRite \<and> pluralFitting privateRite) \<and> \<not> (\<forall> c. oneRespondent c \<longrightarrow> \<not> pluralFitting c)"
  using assms by blast

end
