theory Aquinas_OneRationalWillForAnEndAndForTheMeansOfAttainingIt
  imports Aquinas_TheComparisonOfPracticalReasonsAndTheAcceptanceOfAMeans Being_And_Will
begin

lemma a_determinate_wish_for_an_impossible_object_is_not_a_choice_of_means_within_ones_power:
  fixes unattainable means :: "'object"
    and wished canDo chosen :: "'object \<Rightarrow> bool"
  assumes "wished unattainable \<and> \<not> canDo unattainable"
    "chosen means"
    "\<forall> x. chosen x \<longrightarrow> canDo x"
  shows "(wished unattainable \<and> \<not> chosen unattainable) \<and> means \<noteq> unattainable \<and> \<not> (\<forall> x. wished x \<longrightarrow> chosen x)"
  using assms by blast

lemma the_object_sought_for_its_own_sake_and_the_object_sought_as_a_means_distinguish_acts_before_distinguishing_powers:
  fixes wish choice :: "'act"
    and health treatment :: "'object"
    and will :: "'power"
    and objectOf :: "'act \<Rightarrow> 'object"
    and belongs :: "'act \<Rightarrow> 'power"
  assumes "objectOf wish = health \<and> objectOf choice = treatment"
    "health \<noteq> treatment"
    "belongs wish = will \<and> belongs choice = will"
  shows "wish \<noteq> choice \<and> belongs wish = belongs choice \<and> \<not> (\<forall> a b. a \<noteq> b \<longrightarrow> belongs a \<noteq> belongs b)"
  using assms by metis

lemma an_active_and_a_receptive_intellectual_office_do_not_by_counting_alone_yield_two_appetitive_faculties:
  fixes agent receptive :: "'cognitive"
    and will :: "'appetitive"
    and counterpart :: "'cognitive \<Rightarrow> 'appetitive"
  assumes "agent \<noteq> receptive"
    "counterpart agent = will \<and> counterpart receptive = will"
  shows "counterpart agent = counterpart receptive \<and> \<not> (\<forall> x y. counterpart x = counterpart y \<longrightarrow> x = y)"
  using assms by metis

lemma the_assumed_rational_humanity_has_a_natural_will_distinct_from_the_divine_will_in_damascenes_argument:
  fixes human divine :: "'nature"
    and belongs :: "'power \<Rightarrow> 'nature \<Rightarrow> bool"
    and intact :: "'nature \<Rightarrow> bool"
  assumes "intact human"
    "intact divine"
    "\<forall> n. intact n \<longrightarrow> (\<exists> w. belongs w n)"
    "\<forall> w x y. belongs w x \<longrightarrow> belongs w y \<longrightarrow> x = y"
    "human \<noteq> divine"
  shows "(\<exists> h d. belongs h human \<and> belongs d divine \<and> h \<noteq> d) \<and> \<not> (\<exists> w. belongs w human \<and> belongs w divine)"
  proof -
  have two: "\<exists>h d. belongs h human \<and> belongs d divine \<and> h \<noteq> d" using the_two_natures_require_distinct_natural_wills[where human=human and divine=divine and belongs=belongs and intact=intact] assms by blast
  show ?thesis using two assms by blast
qed

lemma one_power_for_understanding_and_reasoning_supports_one_power_for_willing_and_choosing_given_the_proportion_of_their_acts:
  fixes endAct meansAct :: "'act"
    and simple discursive :: "'stage"
    and cognitivePartner :: "'act \<Rightarrow> 'stage"
    and cognitivePower :: "'stage \<Rightarrow> 'stage"
    and appetitivePower :: "'act \<Rightarrow> 'act"
    and proportion :: "'stage \<Rightarrow> 'act"
  assumes "cognitivePartner endAct = simple"
    "cognitivePartner meansAct = discursive"
    "simple \<noteq> discursive"
    "cognitivePower simple = cognitivePower discursive"
    "\<forall> a. appetitivePower a = proportion (cognitivePower (cognitivePartner a))"
  shows "endAct \<noteq> meansAct \<and> appetitivePower endAct = appetitivePower meansAct \<and> \<not> (\<forall> x y. appetitivePower x = appetitivePower y \<longrightarrow> x = y)"
  proof -
  note h = willing_and_choosing_share_the_same_appetitive_power[where willing=endAct and choosing=meansAct and simple=simple and discursive=discursive and cognitivePartner=cognitivePartner and cognitivePower=cognitivePower and appetitivePower=appetitivePower and proportion=proportion, OF assms(1,2,4,5)]
  show ?thesis using h assms by metis
qed

lemma a_directed_wish_has_a_determinate_object_while_employing_the_existing_power_to_will:
  fixes first second :: "'act"
    and health rest :: "'object"
    and will :: "'power"
    and objectOf :: "'act \<Rightarrow> 'object"
    and powerOf :: "'act \<Rightarrow> 'power"
  assumes "objectOf first = health \<and> objectOf second = rest"
    "health \<noteq> rest"
    "powerOf first = will \<and> powerOf second = will"
  shows "first \<noteq> second \<and> powerOf first = powerOf second \<and> \<not> (\<forall> a b. powerOf a = powerOf b \<longrightarrow> objectOf a = objectOf b)"
  using assms by metis

lemma distinct_acts_of_will_can_have_a_single_power_just_as_a_principle_and_its_conclusion_are_known_by_one_intellect:
  fixes reason understanding :: "'power"
    and principle conclusion :: "'stage"
    and office :: "'stage \<Rightarrow> 'power"
    and appetiteFor :: "'power \<Rightarrow> 'power"
  assumes "office principle = understanding"
    "office conclusion = reason"
    "office principle = office conclusion"
  shows "reason = understanding \<and> appetiteFor reason = appetiteFor understanding"
  proof -
  note h = reasoning_starts_and_ends_in_the_power_of_understanding[where reason=reason and understanding=understanding and initialPrinciple=principle and conclusion=conclusion and powerAt=office, OF assms]
  show ?thesis using h by simp
qed

lemma the_intellects_presentation_of_an_object_can_move_the_will_without_duplicating_the_intellectual_pair_within_appetite:
  fixes active receptive will :: "'power"
    and good :: "'object"
    and makesIntelligible receives presents moves :: "'power \<Rightarrow> 'object \<Rightarrow> bool"
    and moverFor :: "'object \<Rightarrow> 'power \<Rightarrow> bool"
  assumes "makesIntelligible active good \<and> receives receptive good"
    "\<forall> p x. receives p x \<longrightarrow> presents p x"
    "\<forall> p x. presents p x \<longrightarrow> moverFor x will"
    "\<forall> x. moverFor x will \<longrightarrow> moves will x"
    "active \<noteq> receptive"
  shows "(presents receptive good \<and> moverFor good will \<and> moves will good) \<and> (\<exists> p q. p \<noteq> q \<and> makesIntelligible p good \<and> receives q good)"
  using assms by blast

end
