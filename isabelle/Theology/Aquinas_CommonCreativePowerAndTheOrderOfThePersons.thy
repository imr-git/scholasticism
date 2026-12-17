theory Aquinas_CommonCreativePowerAndTheOrderOfThePersons
  imports Aquinas_WhyACreatedInstrumentCannotConferBeingAbsolutely
begin

lemma priority_of_a_personal_procession_cannot_by_itself_assign_an_external_effect_exclusively_to_one_person:
  fixes personal creaturely :: "'kind"
    and father son :: "'person"
    and grounds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and actsIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "grounds personal creaturely"
    "actsIn father creaturely \<and> actsIn son creaturely"
    "son \<noteq> father"
  shows "(grounds personal creaturely \<and> actsIn father creaturely) \<and> \<not> (\<forall> p. actsIn p creaturely \<longrightarrow> p = father)"
  using assms by blast

lemma the_creeds_three_descriptions_can_differ_while_their_bearers_share_one_causal_work:
  fixes father son spirit :: "'person"
    and clause operation :: "'person \<Rightarrow> 'kind"
  assumes "clause father \<noteq> clause son \<and> clause son \<noteq> clause spirit"
    "operation father = operation son \<and> operation son = operation spirit"
  shows "(clause father \<noteq> clause son \<and> operation father = operation spirit) \<and> \<not> (\<forall> x y. clause x \<noteq> clause y \<longrightarrow> operation x \<noteq> operation y)"
  using assms by metis

lemma the_common_causality_of_the_attributes_does_not_decide_which_one_best_expresses_a_given_effect:
  fixes wisdom power :: "'kind"
    and orderedWork :: "'person"
    and causal fitting :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "causal wisdom orderedWork \<and> causal power orderedWork"
    "fitting wisdom orderedWork \<and> \<not> fitting power orderedWork"
  shows "(\<exists> x. causal x orderedWork \<and> fitting x orderedWork) \<and> \<not> (\<forall> x y. causal x orderedWork \<longrightarrow> causal y orderedWork \<longrightarrow> (fitting x orderedWork \<longleftrightarrow> fitting y orderedWork))"
  using assms by blast

lemma the_evangelical_testimonies_collected_by_dionysius_give_all_three_persons_the_work_of_giving_life:
  fixes father son spirit :: "'person"
    and givesLife :: "'person \<Rightarrow> bool"
  assumes "givesLife father \<and> givesLife son"
    "givesLife spirit"
    "father \<noteq> spirit"
  shows "(givesLife father \<and> givesLife son \<and> givesLife spirit) \<and> \<not> (\<forall> p. givesLife p \<longrightarrow> p = spirit)"
  using assms by blast

lemma the_one_essence_as_principle_of_being_yields_one_creative_power_in_three_distinct_persons:
  fixes father son spirit :: "'person"
    and nature creativePower :: "'person \<Rightarrow> 'kind"
    and powerFrom :: "'kind \<Rightarrow> 'kind"
  assumes "nature father = nature son \<and> nature son = nature spirit"
    "\<forall> p. creativePower p = powerFrom (nature p)"
    "father \<noteq> son"
  shows "(creativePower father = creativePower son \<and> creativePower son = creativePower spirit) \<and> \<not> (\<forall> x y. creativePower x = creativePower y \<longrightarrow> x = y)"
  using one_creative_principle_common_to_the_persons[where father=father and son=son and spirit=spirit and nature=nature and powerFrom=powerFrom and creativePower=creativePower, OF assms(1,2)] assms(3) by blast

lemma the_word_and_love_in_the_artisan_account_ground_the_known_form_and_the_willed_work_in_one_production:
  fixes work :: "'person"
    and effect :: "'person \<Rightarrow> bool"
    and plan :: "'person \<Rightarrow> 'kind"
    and produces chosen :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and knownForm :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. effect x \<longrightarrow> knownForm (plan x)"
    "\<forall> x. effect x \<longrightarrow> chosen (plan x) x"
    "\<forall> f x. knownForm f \<longrightarrow> chosen f x \<longrightarrow> produces f x"
    "effect work"
  shows "(\<exists> f. knownForm f \<and> chosen f work \<and> produces f work) \<and> \<not> (\<forall> f. produces f work \<longrightarrow> \<not> chosen f work)"
  using a_produced_work_has_a_known_plan_and_a_determination_of_will_under_the_artisan_account[where work=work and effect=effect and plan=plan and produces=produces and chosen=chosen and knownForm=knownForm, OF assms] by blast

lemma word_and_love_can_ground_the_mode_of_one_external_work_without_making_its_power_exclusive:
  fixes work :: "'kind"
    and father son :: "'person"
    and planned willed realized :: "'kind \<Rightarrow> bool"
    and doesWork :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "realized work"
    "\<forall> w. realized w \<longrightarrow> planned w \<and> willed w"
    "doesWork father work \<and> doesWork son work"
    "son \<noteq> father"
  shows "(planned work \<and> willed work) \<and> \<not> (\<forall> a. doesWork a work \<longrightarrow> a = father)"
  using assms by blast

lemma the_sons_receiving_his_power_establishes_an_order_in_the_same_shared_work:
  fixes father son :: "'person"
    and creation :: "'kind"
    and actsByOwnPower received powerFromSelf :: "'person \<Rightarrow> bool"
    and works :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actsByOwnPower son"
    "received son"
    "\<forall> p. powerFromSelf p \<longrightarrow> \<not> received p"
    "\<forall> w. works father w \<longrightarrow> works son w"
    "works father creation"
  shows "(works father creation \<and> works son creation) \<and> (actsByOwnPower son \<and> \<not> powerFromSelf son)"
  using the_son_can_act_by_his_own_power_received_from_the_father_in_every_work_the_father_does[where father=father and son=son and actsByOwnPower=actsByOwnPower and received=received and powerFromSelf=powerFromSelf and works=works, OF assms(1,2,3,4)] assms(1,5) by blast

lemma three_aspects_of_the_creative_work_fit_its_attribution_to_power_wisdom_and_goodness:
  fixes making ordering governing power wisdom goodness :: "'kind"
    and father son spirit :: "'person"
    and aspect :: "'kind \<Rightarrow> 'kind"
    and attributed :: "'kind \<Rightarrow> 'person"
  assumes "(aspect making = power \<and> aspect ordering = wisdom) \<and> aspect governing = goodness"
    "(attributed power = father \<and> attributed wisdom = son) \<and> attributed goodness = spirit"
  shows "(attributed (aspect making) = father \<and> attributed (aspect ordering) = son) \<and> attributed (aspect governing) = spirit"
  using assms by metis

lemma a_common_divine_source_is_compatible_with_specific_references_of_order_justification_and_creation:
  fixes order justification creation :: "'person"
    and wisdom mercy power :: "'kind"
    and properConsideration :: "'person \<Rightarrow> 'kind"
    and divineWork :: "'person \<Rightarrow> bool"
  assumes "divineWork order \<and> divineWork justification \<and> divineWork creation"
    "(properConsideration order = wisdom \<and> properConsideration justification = mercy) \<and> properConsideration creation = power"
    "wisdom \<noteq> power"
  shows "(\<exists> x. divineWork x \<and> properConsideration x = mercy) \<and> \<not> (\<forall> x y. divineWork x \<longrightarrow> divineWork y \<longrightarrow> properConsideration x = properConsideration y)"
  using assms by metis

end
