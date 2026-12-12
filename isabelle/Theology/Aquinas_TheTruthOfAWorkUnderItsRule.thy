theory Aquinas_TheTruthOfAWorkUnderItsRule
  imports Aquinas_JusticeInDistributionAndTheGroundOfWhatIsDue
begin

lemma locating_justice_in_the_will_and_truth_in_the_intellect_excludes_their_connection_only_under_an_exclusivity_rule:
  fixes justice :: "'kind"
    and inWill inReason trueAsMeasured :: "'kind \<Rightarrow> bool"
  assumes "inWill justice"
    "\<forall> x. inWill x \<longrightarrow> \<not> inReason x"
    "\<forall> x. trueAsMeasured x \<longrightarrow> inReason x"
  shows "\<not> trueAsMeasured justice"
  using assms by auto

lemma distinguishing_the_virtue_of_truthfulness_excludes_the_truth_of_justice_only_if_every_true_act_is_self_disclosure:
  fixes justWork :: "'kind"
    and selfDisclosure trueAsWork :: "'kind \<Rightarrow> bool"
  assumes "\<not> selfDisclosure justWork"
    "\<forall> x. trueAsWork x \<longrightarrow> selfDisclosure x"
  shows "\<not> trueAsWork justWork"
  using assms by auto

lemma the_psalm_yields_a_meeting_of_mercy_and_justice_under_aquinass_interpretation_of_its_word_truth:
  fixes mercy truth justice peace :: "'kind"
    and meets kisses :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and reading :: "'kind \<Rightarrow> 'kind"
  assumes "meets mercy truth \<and> kisses justice peace"
    "reading truth = justice"
    "\<forall> x. meets mercy x \<longrightarrow> meets mercy (reading x)"
  shows "meets mercy justice \<and> kisses justice peace"
  using assms(1,2) assms(3)[rule_format,of truth] by simp

lemma the_artisans_work_and_the_observers_knowledge_can_conform_to_one_another_under_opposite_directions_of_measurement:
  fixes house :: "'person"
    and maker observer :: "'kind"
    and originates conforms trueRelative observed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and trueReport :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "originates house maker"
    "\<forall> x i. originates x i \<longrightarrow> conforms x i \<longrightarrow> trueRelative x i"
    "conforms house maker"
    "\<not> originates house observer"
    "observed house observer"
    "\<forall> x i. observed x i \<longrightarrow> trueReport i x"
  shows "trueRelative house maker \<and> trueReport observer house \<and> \<not> originates house observer"
  using a_house_is_measured_by_the_builders_concept_even_when_a_spectator_also_knows_it[where house=house and builder=maker and spectator=observer and originates=originates and conforms=conforms and trueRelative=trueRelative and observed=observed, OF assms(1-5)] assms(6) by blast

lemma the_work_called_just_meets_the_measure_of_truth_because_its_order_agrees_with_wisdom:
  fixes wisdom :: "'kind"
    and just trueAsWork :: "'person \<Rightarrow> bool"
    and orderedBy agrees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. just x \<longrightarrow> orderedBy x wisdom"
    "\<forall> x f. orderedBy x f \<longrightarrow> agrees x f"
    "\<forall> x. agrees x wisdom \<longrightarrow> trueAsWork x"
  shows "\<forall> x. just x \<longrightarrow> trueAsWork x"
  using justice_as_conformity_to_wisdom[where wisdom=wisdom and just=just and orderedBy=orderedBy and agreesWith=agrees, OF assms(1,2)] assms(3) by blast

lemma an_intellectual_rule_and_a_voluntary_command_can_regulate_the_same_just_work:
  fixes work law commandAct :: "'kind"
    and prescribes executes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and intellectual voluntary :: "'kind \<Rightarrow> bool"
  assumes "intellectual law \<and> prescribes law work"
    "voluntary commandAct \<and> executes commandAct work"
  shows "(\<exists> r. intellectual r \<and> prescribes r work) \<and> (\<exists> c. voluntary c \<and> executes c work)"
  using assms by auto

lemma agreement_of_a_sign_with_what_it_signifies_and_agreement_of_a_work_with_its_rule_have_different_domains:
  fixes speech work :: "'kind"
    and matchesPerson matchesRule selfReport :: "'kind \<Rightarrow> bool"
  assumes "selfReport speech \<and> matchesPerson speech"
    "matchesRule work \<and> \<not> selfReport work"
  shows "(\<exists> x. selfReport x \<and> matchesPerson x) \<and> \<not> (\<forall> x. matchesRule x \<longrightarrow> selfReport x)"
  using assms by auto

end
