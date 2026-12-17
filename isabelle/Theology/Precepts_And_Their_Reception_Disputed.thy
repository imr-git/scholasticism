theory Precepts_And_Their_Reception_Disputed
  imports Exercise_Of_Intellect_Disputed Faith_Precepts
begin

lemma the_argument_from_hebrews_needs_a_principle_that_necessary_conditions_receive_express_commands:
  fixes pleasesGod believes :: "'a \<Rightarrow> bool"
    and requiresExpressPrecept :: "('a \<Rightarrow> bool) \<Rightarrow> bool"
  assumes "\<forall> a. pleasesGod a \<longrightarrow> believes a"
    "\<forall> p. (\<forall> a. pleasesGod a \<longrightarrow> p a) \<longrightarrow> requiresExpressPrecept p"
  shows "requiresExpressPrecept believes"
  using assms by blast

lemma typological_inclusion_implies_an_earlier_express_command_only_under_an_extra_assumption_about_expression:
  fixes explicitInNew figuredInOld explicitInOld :: "'c \<Rightarrow> bool"
    and commandOfBelief :: "'c"
  assumes "explicitInNew commandOfBelief"
    "\<forall> c. explicitInNew c \<longrightarrow> figuredInOld c"
    "\<forall> c. figuredInOld c \<longrightarrow> explicitInOld c"
  shows "explicitInOld commandOfBelief"
  using assms by blast

lemma a_prohibition_of_an_opposite_yields_an_express_positive_precept_only_under_the_objectors_parity:
  fixes prohibited commanded :: "'a \<Rightarrow> bool"
    and opposite :: "'a \<Rightarrow> 'a"
    and foreignWorship faith :: "'a"
  assumes "prohibited foreignWorship"
    "opposite foreignWorship = faith"
    "\<forall> a. prohibited a \<longrightarrow> commanded (opposite a)"
  shows "commanded faith"
  using assms by metis

lemma the_passover_instruction_exhibits_an_express_command_regarding_an_outward_act_of_faith:
  fixes commanded explainsPassover outwardProfession :: "'a \<Rightarrow> bool"
    and instruction :: "'a"
  assumes "commanded instruction \<and> explainsPassover instruction"
    "\<forall> a. explainsPassover a \<longrightarrow> outwardProfession a"
  shows "\<exists> a. commanded a \<and> outwardProfession a"
  using assms by blast

lemma a_broad_use_of_law_places_the_exhortation_in_sirach_within_the_law:
  fixes oldTestament underBroadLaw containsExhortationToTrust :: "'b \<Rightarrow> bool"
    and sirach :: "'b"
  assumes "oldTestament sirach"
    "\<forall> b. oldTestament b \<longrightarrow> underBroadLaw b"
    "containsExhortationToTrust sirach"
  shows "\<exists> b. underBroadLaw b \<and> containsExhortationToTrust b"
  using assms by blast

lemma pauls_distinction_between_works_and_faith_excludes_an_express_precept_only_on_an_exclusive_reading:
  fixes lawOfWorks lawOfFaith givesExpressFaithPrecept :: "'l \<Rightarrow> bool"
    and oldLaw :: "'l"
  assumes "lawOfWorks oldLaw"
    "\<forall> l. lawOfWorks l \<longrightarrow> \<not> lawOfFaith l"
    "\<forall> l. givesExpressFaithPrecept l \<longrightarrow> lawOfFaith l"
  shows "\<not> givesExpressFaithPrecept oldLaw"
  using assms by blast

lemma the_necessity_of_a_beginning_explains_why_it_is_presupposed_in_receiving_the_law:
  fixes receivesDivineLaw subjectToGod recognizesGod :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "receivesDivineLaw hearer"
    "\<forall> p. receivesDivineLaw p \<longrightarrow> subjectToGod p"
    "\<forall> p. subjectToGod p \<longrightarrow> recognizesGod p"
  shows "recognizesGod hearer"
  using assms by (rule receiving_divine_law_presupposes_some_recognition_of_its_lawgiver)

lemma johns_two_clauses_support_a_presupposed_belief_and_a_further_christological_command:
  fixes presupposed newlyCommanded :: "'c \<Rightarrow> bool"
    and oneGod incarnate :: "'c"
  assumes "presupposed oneGod"
    "newlyCommanded incarnate"
    "oneGod \<noteq> incarnate"
  shows "\<exists> x y. presupposed x \<and> newlyCommanded y \<and> x \<noteq> y"
  using assms by blast

lemma a_prohibition_can_protect_an_already_presupposed_faith_against_a_particular_defect:
  fixes threatensFaith prohibited :: "'a \<Rightarrow> bool"
    and idolatry :: "'a"
    and monotheismPresupposed :: "bool"
  assumes "monotheismPresupposed"
    "threatensFaith idolatry"
    "monotheismPresupposed \<longrightarrow> (\<forall> a. threatensFaith a \<longrightarrow> prohibited a)"
  shows "\<exists> a. threatensFaith a \<and> prohibited a"
  using assms by blast

lemma teaching_or_confessing_the_faith_already_presupposes_a_believing_subject:
  fixes teachesFaith confessesFaith actsAsBeliever acknowledgesGod :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. teachesFaith p \<longrightarrow> actsAsBeliever p"
    "\<forall> p. confessesFaith p \<longrightarrow> actsAsBeliever p"
    "\<forall> p. actsAsBeliever p \<longrightarrow> acknowledgesGod p"
  shows "\<forall> p. teachesFaith p \<or> confessesFaith p \<longrightarrow> acknowledgesGod p"
  using assms by blast

lemma the_addressees_of_sirach_can_already_believe_while_being_exhorted_to_trust_a_promise:
  fixes fearsGod believesGodExists urgedToTrustPromise :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "fearsGod hearer"
    "\<forall> p. fearsGod p \<longrightarrow> believesGodExists p"
    "urgedToTrustPromise hearer"
  shows "\<exists> p. believesGodExists p \<and> urgedToTrustPromise p"
  using assms by blast

lemma an_order_of_practical_dependence_gives_an_order_of_precepts_only_if_the_two_orders_agree:
  fixes directs precedesInLife precedesInCode :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and knowing acting :: "'a"
  assumes "directs knowing acting"
    "\<forall> x y. directs x y \<longrightarrow> precedesInLife x y"
    "\<forall> x y. precedesInLife x y \<longrightarrow> precedesInCode x y"
  shows "precedesInCode knowing acting"
  using assms by blast

lemma the_teacher_must_first_learn_but_a_command_to_teach_does_not_alone_specify_the_wording_for_learners:
  fixes teachesFromKnowledge hasLearned isPrepared :: "'p \<Rightarrow> bool"
    and elder :: "'p"
  assumes "teachesFromKnowledge elder"
    "\<forall> p. teachesFromKnowledge p \<longrightarrow> isPrepared p"
    "\<forall> p. isPrepared p \<longrightarrow> hasLearned p"
  shows "hasLearned elder"
  using assms by blast

lemma the_comparison_of_king_and_priest_needs_a_rule_about_separately_stating_the_more_necessary_duty:
  fixes greaterNeed :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and expressCommand :: "'r \<Rightarrow> bool"
    and priest king :: "'r"
  assumes "greaterNeed priest king"
    "expressCommand king"
    "\<forall> x y. greaterNeed x y \<longrightarrow> expressCommand y \<longrightarrow> expressCommand x"
  shows "expressCommand priest"
  using assms by blast

lemma a_continuous_conscious_meditation_cannot_extend_to_every_moment_of_sleep:
  fixes sleeping consciouslyMeditating :: "'t \<Rightarrow> bool"
    and moment :: "'t"
  assumes "sleeping moment"
    "\<forall> t. sleeping t \<longrightarrow> \<not> consciouslyMeditating t"
  shows "\<not> (\<forall> t. consciouslyMeditating t)"
  using assms by blast

lemma deuteronomy_links_hearing_the_law_with_a_public_judgment_that_its_people_are_wise:
  fixes hearsPrecepts callsPeopleWise callsPeopleUnderstanding :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "hearsPrecepts witness"
    "\<forall> p. hearsPrecepts p \<longrightarrow> callsPeopleWise p \<and> callsPeopleUnderstanding p"
  shows "\<exists> p. hearsPrecepts p \<and> callsPeopleWise p \<and> callsPeopleUnderstanding p"
  using assms by blast

lemma learning_these_particular_precepts_requires_that_their_content_be_proposed:
  fixes preceptsProposed ableToStudyThosePrecepts :: "'t \<Rightarrow> bool"
    and earlier :: "'t"
  assumes "\<not> preceptsProposed earlier"
    "\<forall> t. ableToStudyThosePrecepts t \<longrightarrow> preceptsProposed t"
  shows "\<not> ableToStudyThosePrecepts earlier"
  using assms by blast

lemma a_precept_addressed_to_a_teacher_can_reach_a_learner_through_that_teacher:
  fixes directlyAddressed reachesLearner :: "'p \<Rightarrow> bool"
    and teaches :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and elder child :: "'p"
  assumes "directlyAddressed elder"
    "teaches elder child"
    "\<forall> e c. directlyAddressed e \<longrightarrow> teaches e c \<longrightarrow> reachesLearner c"
  shows "\<exists> e. directlyAddressed e \<and> teaches e child \<and> reachesLearner child"
  using assms by blast

lemma appointment_to_an_office_can_already_include_a_duty_of_learning:
  fixes appointedPriest entrustedWithLaw mustLearnLaw :: "'p \<Rightarrow> bool"
    and priest :: "'p"
  assumes "appointedPriest priest"
    "\<forall> p. appointedPriest p \<longrightarrow> entrustedWithLaw p"
    "\<forall> p. entrustedWithLaw p \<longrightarrow> mustLearnLaw p"
  shows "mustLearnLaw priest"
  using assms by blast

lemma regulation_of_every_act_by_law_is_compatible_with_an_interval_without_explicit_meditation:
  fixes regulatedByLaw consciouslyConsidersLaw :: "'a \<Rightarrow> bool"
    and interval :: "'a"
  assumes "\<forall> a. regulatedByLaw a"
    "\<not> consciouslyConsidersLaw interval"
  shows "(\<forall> a. regulatedByLaw a) \<and> \<not> (\<forall> a. consciouslyConsidersLaw a)"
  using assms by blast

end
