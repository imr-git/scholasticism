theory Aquinas_CommonIndwellingAndThePersonalConditionOfMission
  imports Aquinas_TheGraceThatDisposesAPersonForDivineIndwelling
begin

lemma unqualified_identification_of_giving_and_sending_would_make_the_father_send_himself:
  fixes father creature :: "'person"
    and possesses :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and givesTo :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and sends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "possesses creature father"
    "\<forall> c. possesses c father \<longrightarrow> givesTo father father c"
    "\<forall> giver gift c. givesTo giver gift c \<longrightarrow> sends giver gift"
  shows "sends father father \<and> (\<exists> g c. givesTo g g c)"
  using assms by blast

lemma the_common_presence_named_in_john_implies_three_missions_only_if_indwelling_is_sufficient:
  fixes father son spirit :: "'person"
    and dwells sent :: "'person \<Rightarrow> bool"
  assumes "dwells father \<and> dwells son"
    "dwells spirit"
    "\<forall> p. dwells p \<longrightarrow> sent p"
  shows "(sent father \<and> sent son \<and> sent spirit) \<and> \<not> (\<forall> p. dwells p \<longrightarrow> \<not> sent p)"
  using assms by blast

lemma a_predicate_outside_the_lists_of_persons_and_notions_would_be_common_under_the_objectors_exhaustive_rule:
  fixes father son :: "'person"
    and mission :: "'kind"
    and namesPerson namesParticularNotion :: "'kind \<Rightarrow> bool"
    and applies :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "applies mission son"
    "\<not> namesPerson mission \<and> \<not> namesParticularNotion mission"
    "\<forall> t p q. \<not> namesPerson t \<longrightarrow> \<not> namesParticularNotion t \<longrightarrow> applies t p \<longrightarrow> applies t q"
  shows "applies mission father \<and> (\<forall> p. applies mission p)"
  using assms by blast

lemma the_absence_of_a_text_sending_the_father_has_a_different_scope_from_a_claim_about_every_form_of_presence:
  fixes father son spirit :: "'person"
    and textSends :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> v. \<not> textSends v father"
    "\<exists> v. textSends v son"
    "\<exists> v. textSends v spirit"
  shows "(\<not> (\<exists> v. textSends v father) \<and> (\<exists> v. textSends v son)) \<and> father \<noteq> spirit"
  using assms by metis

lemma mission_is_restricted_to_the_son_and_spirit_by_the_personal_source_condition:
  fixes father son spirit :: "'person"
    and divine fromAnother sent :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. divine p \<longrightarrow> p = father \<or> p = son \<or> p = spirit"
    "\<forall> p. sent p \<longrightarrow> fromAnother p"
    "\<not> fromAnother father"
    "fromAnother son \<and> fromAnother spirit"
  shows "(\<not> sent father \<and> son \<noteq> father \<and> spirit \<noteq> father) \<and> (\<forall> p. divine p \<longrightarrow> sent p \<longrightarrow> p = son \<or> p = spirit)"
  using assms by metis

lemma the_father_can_give_himself_freely_while_received_origin_excludes_his_being_given_in_the_authoritative_sense:
  fixes father creature :: "'person"
    and freeGift :: "'person \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and source givesAsSource :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "freeGift father father creature"
    "\<forall> p q. givesAsSource p q \<longrightarrow> source q p"
    "\<forall> p. \<not> source father p"
  shows "(freeGift father father creature \<and> \<not> (\<exists> p. givesAsSource p father)) \<and> \<not> (\<forall> p q c. freeGift p q c \<longrightarrow> givesAsSource p q)"
  using assms by blast

lemma the_fathers_indwelling_and_newly_being_known_leave_his_origin_condition_unsatisfied:
  fixes father :: "'person"
    and known fromAnother sent dwells givesGrace :: "'person \<Rightarrow> bool"
  assumes "known father"
    "\<not> fromAnother father"
    "\<forall> p. sent p \<longrightarrow> fromAnother p"
    "dwells father \<and> givesGrace father"
  shows "((\<exists> p. known p \<and> \<not> sent p) \<and> dwells father \<and> givesGrace father) \<and> \<not> (\<forall> p. dwells p \<longrightarrow> sent p)"
  using being_made_known_is_insufficient_to_call_the_father_sent[where father=father and known=known and fromAnother=fromAnother and sent=sent, OF assms(1,2,3)] assms by blast

lemma including_origin_in_general_does_not_make_mission_the_name_of_one_special_notion:
  fixes filiation procession :: "'kind"
    and fromAnother :: "'kind \<Rightarrow> bool"
  assumes "fromAnother filiation \<and> fromAnother procession"
    "filiation \<noteq> procession"
  shows "(\<exists> x y. fromAnother x \<and> fromAnother y \<and> x \<noteq> y) \<and> \<not> (\<forall> x. fromAnother x \<longrightarrow> x = filiation)"
  using the_general_account_of_origin_can_apply_to_both_birth_and_procession_without_becoming_a_third_private_property[where birth=filiation and procession=procession and naturalOrigin=fromAnother, OF assms] .

end
