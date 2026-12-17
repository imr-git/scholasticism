theory Aquinas_TheEndCommunicatedByTheFirstAgent
  imports Aquinas_TheModelInTheMindAndTheMaterialInstance Action_For_An_End
begin

lemma the_first_agent_is_barred_from_acting_for_an_end_only_if_every_end_supplies_a_lack:
  fixes god :: "'person"
    and aims needs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> a e. aims a e \<longrightarrow> needs a e"
    "\<forall> e. \<not> needs god e"
  shows "(\<forall> e. \<not> aims god e) \<and> \<not> (\<exists> e. aims god e)"
  using assms by blast

lemma the_numerical_difference_between_a_generator_and_the_products_form_yields_the_objection_only_if_the_proximate_form_exhausts_the_end:
  fixes god productForm :: "'kind"
    and finalCause :: "'kind \<Rightarrow> bool"
  assumes "god \<noteq> productForm"
    "\<forall> e. finalCause e \<longrightarrow> e = productForm"
    "finalCause productForm"
  shows "(finalCause productForm \<and> \<not> finalCause god) \<and> \<not> (\<forall> e. finalCause e)"
  using assms by blast

lemma the_absence_of_conscious_knowledge_excludes_a_universal_end_only_if_every_appetite_knows_its_ultimate_object:
  fixes creature :: "'person"
    and god :: "'kind"
    and seeks knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> knows creature god"
    "\<forall> p g. seeks p g \<longrightarrow> knows p g"
  shows "\<not> seeks creature god \<and> \<not> (\<forall> p. seeks p god)"
  using assms by blast

lemma placing_the_final_cause_before_the_efficient_cause_would_make_god_prior_to_himself_only_if_the_order_were_between_bearers:
  fixes finalBearer efficientBearer :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "finalBearer = efficientBearer"
    "\<forall> x. \<not> prior x x"
  shows "\<not> prior finalBearer efficientBearer \<and> (prior finalBearer efficientBearer \<longrightarrow> finalBearer \<noteq> efficientBearer)"
  using assms by metis

lemma proverbs_supplies_the_identity_of_the_end_in_aquinass_latin_reading_while_a_purpose_for_each_work_alone_does_not:
  fixes work :: "'person"
    and god other :: "'kind"
    and intended :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "other \<noteq> god"
    "intended work other"
    "\<forall> x. intended work x \<longrightarrow> x = other"
  shows "(\<exists> e. intended work e) \<and> \<not> intended work god"
  using assms by metis

lemma determinate_reception_of_a_form_requires_a_directed_agent_in_the_nonaccidental_case:
  fixes matter :: "'kind"
    and form :: "'person"
    and acquires :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and moves :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and directed :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> s f. acquires s f \<longrightarrow> (\<exists> agent. moves agent s f)"
    "\<forall> agent s f. moves agent s f \<longrightarrow> directed agent f"
    "acquires matter form"
  shows "(\<exists> agent. moves agent matter form \<and> directed agent form) \<and> \<not> (\<forall> agent. \<not> directed agent form)"
  proof -
  have orig: "\<And>s q. acquires s q \<Longrightarrow> \<exists>a. moves a s q" using assms(1) by blast
  have goal: "\<And>a s q. moves a s q \<Longrightarrow> directed a q" using assms(2) by blast
  have result: "(acquires matter form \<longrightarrow> (\<exists>a. moves a matter form \<and> directed a form)) \<and> ((\<forall>a. \<not> directed a form) \<longrightarrow> \<not> acquires matter form)" by (rule removing_every_final_determination_excludes_the_induction_of_a_form[where m=matter and f=form and acquires=acquires and moves=moves and directed=directed]) (fact orig, fact goal)
  show ?thesis using result assms(3) by blast
qed

lemma the_first_agent_can_communicate_the_same_good_that_the_recipient_is_being_disposed_to_receive:
  fixes god creature :: "'person"
    and perfection :: "'kind"
    and intendsToGive seeksToReceive receivesByAct :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intendsToGive god perfection"
    "\<forall> e. intendsToGive god e \<longrightarrow> seeksToReceive creature e"
    "\<forall> e. \<not> receivesByAct god e"
  shows "(intendsToGive god perfection \<and> seeksToReceive creature perfection \<and> \<not> receivesByAct god perfection) \<and> \<not> (\<forall> p e. intendsToGive p e \<longrightarrow> receivesByAct p e)"
  using assms by blast

lemma a_creature_can_reach_a_likeness_of_the_divine_good_through_its_own_proper_perfection:
  fixes divineGood :: "'kind"
    and creature :: "'person \<Rightarrow> bool"
    and own :: "'person \<Rightarrow> 'kind"
    and seeks tendsTo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and likeness :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. creature p \<longrightarrow> seeks p (own p)"
    "\<forall> p. creature p \<longrightarrow> likeness (own p) divineGood"
    "\<forall> p g e. seeks p g \<longrightarrow> likeness g e \<longrightarrow> tendsTo p e"
  shows "(\<forall> p. creature p \<longrightarrow> tendsTo p divineGood) \<and> (\<forall> p. creature p \<longrightarrow> (\<exists> g. seeks p g \<and> likeness g divineGood))"
  using the_divine_good_as_universal_end[where divineGood=divineGood and creature=creature and ownPerfection=own and seeks=seeks and likeness=likeness, OF assms(1,2)] assms(3) by blast

lemma a_benefactor_can_act_for_the_good_communicated_without_seeking_a_private_return:
  fixes god :: "'person"
    and good :: "'kind"
    and communicates seeksReturn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and forGood liberal :: "'person \<Rightarrow> bool"
  assumes "communicates god good"
    "\<forall> x. \<not> seeksReturn god x"
    "\<forall> p e. communicates p e \<longrightarrow> forGood p"
    "\<forall> p. forGood p \<longrightarrow> (\<forall> x. \<not> seeksReturn p x) \<longrightarrow> liberal p"
  shows "(forGood god \<and> liberal god) \<and> \<not> (\<forall> p. forGood p \<longrightarrow> (\<exists> e. seeksReturn p e))"
  using assms by blast

lemma the_form_in_the_generated_subject_can_be_the_proximate_end_of_communicating_the_generators_likeness:
  fixes generator productForm :: "'kind"
    and communicatesLikeness :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and independentEnd :: "'kind \<Rightarrow> bool"
    and nobler :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "communicatesLikeness generator productForm"
    "independentEnd productForm \<longrightarrow> nobler productForm generator"
    "\<not> nobler productForm generator"
  shows "(communicatesLikeness generator productForm \<and> \<not> independentEnd productForm) \<and> \<not> (\<forall> a f. communicatesLikeness a f \<longrightarrow> independentEnd f)"
  using assms by blast

lemma direction_to_an_unknown_good_applies_to_natural_appetite_without_attributing_knowledge_to_it:
  fixes director naturalSubject :: "'person"
    and good :: "'kind"
    and orders :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and aims knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "orders director naturalSubject good"
    "\<forall> a b x. orders a b x \<longrightarrow> aims b x"
    "\<not> knows naturalSubject good"
  shows "(aims naturalSubject good \<and> \<not> knows naturalSubject good) \<and> \<not> (\<forall> a x. aims a x \<longrightarrow> knows a x)"
  proof -
  have inclination: "\<And>a b x. orders a b x \<Longrightarrow> aims b x" using assms(2) by blast
  have result: "aims naturalSubject good \<and> \<not> (\<forall>a x. aims a x \<longrightarrow> knows a x)" by (rule receiving_direction_to_an_end_can_leave_the_directors_end_unknown[where director=director and subject=naturalSubject and g=good and orders=orders and aims=aims and knows=knows]) (fact assms(1), fact inclination, fact assms(3))
  show ?thesis using result assms(3) by blast
qed

lemma three_causal_descriptions_and_the_origin_of_matter_are_compatible_with_one_first_principle:
  fixes endRole agentRole exemplarRole :: "'kind"
    and god matter :: "'person"
    and bearer :: "'kind \<Rightarrow> 'person"
    and beforeInReason :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and prior causes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "bearer endRole = god \<and> bearer agentRole = god \<and> bearer exemplarRole = god"
    "beforeInReason endRole agentRole"
    "\<forall> x. \<not> prior x x"
    "causes god matter"
  shows "(beforeInReason endRole agentRole \<and> \<not> prior (bearer endRole) (bearer agentRole)) \<and> (bearer exemplarRole = bearer agentRole \<and> causes god matter)"
  using assms by metis

end
