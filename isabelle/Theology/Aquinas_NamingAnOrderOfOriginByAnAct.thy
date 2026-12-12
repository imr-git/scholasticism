theory Aquinas_NamingAnOrderOfOriginByAnAct
  imports Aquinas_TheOrderOfPersonalActsAndConstitutiveRelations
begin

lemma classifying_every_action_as_nonrelative_would_put_begetting_on_the_side_of_the_common_substance:
  fixes begetting :: "'kind"
    and action relative essential :: "'kind \<Rightarrow> bool"
  assumes "action begetting"
    "\<forall> k. action k \<longrightarrow> \<not> relative k"
    "\<forall> k. \<not> relative k \<longrightarrow> essential k"
  shows "essential begetting \<and> \<not> relative begetting"
  using assms by blast

lemma a_complete_classification_of_things_signified_excludes_an_extra_thing_but_the_objection_also_assumes_no_further_mode_of_signification:
  fixes substantial relative essentialTerm personalOrProperty :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. substantial k \<or> relative k"
    "\<forall> k. substantial k \<longrightarrow> essentialTerm k"
    "\<forall> k. relative k \<longrightarrow> personalOrProperty k"
  shows "(\<forall> k. essentialTerm k \<or> personalOrProperty k) \<and> \<not> (\<exists> k. \<not> essentialTerm k \<and> \<not> personalOrProperty k)"
  using assms by blast

lemma action_necessarily_involving_a_patient_undergoing_change_would_be_excluded_by_divine_impassibility:
  fixes divine acts undergoes :: "'person \<Rightarrow> bool"
    and changes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. divine p \<longrightarrow> acts p \<longrightarrow> (\<exists> q. divine q \<and> changes p q)"
    "\<forall> p q. changes p q \<longrightarrow> undergoes q"
    "\<forall> q. divine q \<longrightarrow> \<not> undergoes q"
  shows "\<not> (\<exists> p. divine p \<and> acts p)"
  using assms by blast

lemma the_fathers_exclusive_begetting_gives_a_witness_to_an_action_predicated_personally:
  fixes father son :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "divine father \<and> divine son \<and> father \<noteq> son"
    "begets father son"
    "\<forall> p q. begets p q \<longrightarrow> p = father"
  shows "(\<exists> p q. divine p \<and> divine q \<and> begets p q) \<and> \<not> (\<forall> p. divine p \<longrightarrow> (\<exists> q. begets p q))"
  using assms by metis

lemma adequate_expression_of_distinct_personal_origins_requires_an_act_term_for_each_origin_to_be_expressed:
  fixes father son :: "'person"
    and fromPerson :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and designates :: "'kind \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
    and actionWord :: "'kind \<Rightarrow> bool"
  assumes "fromPerson son father"
    "\<forall> p q. fromPerson p q \<longrightarrow> (\<exists> n. designates n p q)"
    "\<forall> n p q. designates n p q \<longrightarrow> fromPerson p q \<longrightarrow> actionWord n"
  shows "(\<exists> n. actionWord n \<and> designates n son father) \<and> \<not> (\<forall> n. designates n son father \<longrightarrow> \<not> actionWord n)"
  using assms by blast

lemma being_a_principle_of_a_creature_does_not_distribute_the_act_of_giving_origin_to_a_divine_person:
  fixes father son spirit creature :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and originates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "originates father creature \<and> originates son creature \<and> originates spirit creature"
    "\<forall> x. divine x \<longrightarrow> \<not> originates spirit x"
    "divine son \<and> originates father son"
  shows "(\<exists> x. divine x \<and> originates father x) \<and> (\<exists> x. originates spirit x) \<and> \<not> (\<exists> x. divine x \<and> originates spirit x)"
  using principle_of_a_creature_need_not_be_principle_of_a_divine_person[where spirit=spirit and creature=creature and divine=divine and originates=originates] assms by blast

lemma the_pairs_generation_and_paternity_and_birth_and_filiation_preserve_one_directed_origin_under_opposite_grammatical_descriptions:
  fixes father son :: "'person"
    and begets fatherOf sonOf begottenOf :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p c. fatherOf p c \<longleftrightarrow> begets p c"
    "\<forall> c p. sonOf c p \<longleftrightarrow> fatherOf p c"
    "\<forall> c p. begottenOf c p \<longleftrightarrow> begets p c"
    "\<forall> p c. begets p c \<longrightarrow> \<not> begets c p"
  shows "(fatherOf father son \<and> begottenOf son father) \<and> (\<forall> c p. sonOf c p \<longleftrightarrow> begottenOf c p) \<and> \<not> sonOf father son"
  using the_terms_father_and_begetter_reverse_the_reference_of_son_and_begotten_without_changing_the_two_persons[where father=father and son=son and begets=begets and fatherOf=fatherOf and sonOf=sonOf and begottenOf=begottenOf] assms by blast

lemma in_the_first_sensible_case_motion_and_its_origin_give_active_and_passive_descriptions_of_one_occurrence:
  fixes mover patient :: "'person"
    and displacement :: "'kind"
    and arisesFrom inPatient :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and actingOn undergoingFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "arisesFrom displacement mover \<and> inPatient displacement patient"
    "\<forall> m p q. arisesFrom m p \<longrightarrow> inPatient m q \<longrightarrow> actingOn p q \<and> undergoingFrom q p"
  shows "(actingOn mover patient \<and> undergoingFrom patient mover) \<and> (\<exists> m. arisesFrom m mover \<and> inPatient m patient)"
  using assms by blast

lemma distinct_modes_of_signifying_the_same_order_require_neither_two_origins_nor_identity_of_the_expressions:
  fixes actWord relationWord :: "'kind"
    and reference mode :: "'kind \<Rightarrow> 'kind"
  assumes "reference actWord = reference relationWord"
    "mode actWord \<noteq> mode relationWord"
  shows "actWord \<noteq> relationWord \<and> \<not> (\<exists> f. \<forall> n. mode n = f (reference n))"
  using assms by metis

lemma a_passive_verbal_form_can_refer_to_the_son_without_entailing_real_passion:
  fixes father son :: "'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and passiveVoice suffers changes :: "'person \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> a b. begets a b \<longrightarrow> passiveVoice b"
    "\<forall> p. suffers p \<longrightarrow> changes p"
    "\<not> changes son"
  shows "(passiveVoice son \<and> \<not> suffers son) \<and> \<not> (\<forall> p. passiveVoice p \<longrightarrow> suffers p)"
  using assms by blast

end
