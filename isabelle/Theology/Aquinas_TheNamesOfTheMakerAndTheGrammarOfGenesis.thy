theory Aquinas_TheNamesOfTheMakerAndTheGrammarOfGenesis
  imports Aquinas_OneAngelicDayAndTheOrderOfTheThingsKnown Lombard_Creation_And_Image
begin

lemma johns_universal_making_through_the_word_requires_an_explicit_fiat_for_heaven_only_if_every_such_making_must_use_that_formula:
  fixes heaven light :: "'kind"
    and made throughWord explicitFiat :: "'kind \<Rightarrow> bool"
  assumes "made heaven \<and> made light"
    "\<forall> x. made x \<longrightarrow> throughWord x"
    "\<not> explicitFiat heaven \<and> explicitFiat light"
  shows "(throughWord heaven \<and> throughWord light) \<and> \<not> (\<forall> x. throughWord x \<longrightarrow> explicitFiat x)"
  using assms by blast

lemma water_exposes_a_gap_only_under_the_demand_that_every_creature_be_named_separately_in_the_first_creation_sentence:
  fixes water :: "'kind"
    and created namedAtOpening namedAfter :: "'kind \<Rightarrow> bool"
  assumes "created water"
    "\<not> namedAtOpening water"
    "namedAfter water"
  shows "(created water \<and> namedAfter water) \<and> \<not> (\<forall> x. created x \<longrightarrow> namedAtOpening x)"
  using assms by blast

lemma the_collective_approval_of_the_works_does_not_give_each_daily_account_a_separate_formula_of_approval:
  fixes initial second :: "'kind"
    and work good explicitApproval :: "'kind \<Rightarrow> bool"
  assumes "work initial \<and> work second"
    "\<forall> x. work x \<longrightarrow> good x"
    "\<not> explicitApproval initial \<and> \<not> explicitApproval second"
  shows "(good initial \<and> good second) \<and> \<not> (\<forall> x. good x \<longrightarrow> explicitApproval x)"
  proof -
  have w: "work second" and n: "\<not> explicitApproval second" using assms by auto
  note h = second_day_refutes_goodness_only_if_expressly_named[where second=second and divineWork=work and good=good and explicitVerdict=explicitApproval, OF w assms(2) n]
  show ?thesis using h assms by blast
qed

lemma reading_the_spirits_hovering_as_displacement_would_exclude_identifying_its_subject_as_divine:
  fixes spirit :: "'kind"
    and divine hovering displaced :: "'kind \<Rightarrow> bool"
  assumes "divine spirit"
    "hovering spirit"
    "\<forall> x. divine x \<longrightarrow> \<not> displaced x"
  shows "(hovering spirit \<and> \<not> displaced spirit) \<and> \<not> (\<forall> x. hovering x \<longrightarrow> displaced x)"
  using assms by blast

lemma a_second_act_of_making_an_already_completed_firmament_is_impossible_under_the_objectors_rule:
  fixes firmament :: "'kind"
    and finished newMaking narratedAgain :: "'kind \<Rightarrow> bool"
  assumes "finished firmament"
    "narratedAgain firmament"
    "\<forall> x. finished x \<longrightarrow> \<not> newMaking x"
  shows "(narratedAgain firmament \<and> \<not> newMaking firmament) \<and> \<not> (\<forall> x. narratedAgain x \<longrightarrow> newMaking x)"
  using assms by blast

lemma naming_morning_and_evening_fails_as_an_exhaustive_list_of_the_days_parts_when_noon_is_distinct_from_both:
  fixes morning noon evening :: "'kind"
    and part :: "'kind \<Rightarrow> bool"
  assumes "part noon"
    "noon \<noteq> morning \<and> noon \<noteq> evening"
  shows "(\<exists> x. part x \<and> x \<noteq> morning \<and> x \<noteq> evening) \<and> \<not> (\<forall> x. part x \<longrightarrow> x = morning \<or> x = evening)"
  using assms by blast

lemma the_cardinal_one_breaks_a_uniform_series_of_ordinal_names_even_when_it_marks_the_same_position_as_first:
  fixes one first :: "'kind"
    and ordinal :: "'kind \<Rightarrow> bool"
    and position :: "'kind \<Rightarrow> nat"
  assumes "\<not> ordinal one \<and> ordinal first"
    "position one = 1 \<and> position first = 1"
  shows "(position one = position first \<and> one \<noteq> first) \<and> \<not> (\<forall> x y. position x = position y \<longrightarrow> (ordinal x \<longleftrightarrow> ordinal y))"
  using assms by metis

lemma the_son_can_be_named_as_beginning_in_one_clause_and_as_exemplary_word_in_another_without_two_principles_of_creation:
  fixes beginning word :: "'kind"
    and son :: "'person"
    and names :: "'kind \<Rightarrow> 'person"
    and usedForFormation :: "'kind \<Rightarrow> bool"
  assumes "names beginning = son"
    "names word = son"
    "\<not> usedForFormation beginning \<and> usedForFormation word"
  shows "(names beginning = names word \<and> beginning \<noteq> word) \<and> \<not> (\<forall> x y. names x = names y \<longrightarrow> (usedForFormation x \<longleftrightarrow> usedForFormation y))"
  using assms by metis

lemma the_extremes_can_include_a_moving_element_which_is_neither_endpoint_and_the_psalm_can_include_fire_under_earth:
  fixes medium heaven earth :: "'kind"
    and toward :: "'kind \<Rightarrow> 'kind"
    and covered :: "'kind \<Rightarrow> bool"
  assumes "toward medium = heaven \<or> toward medium = earth"
    "\<forall> x. (toward x = heaven \<or> toward x = earth) \<longrightarrow> covered x"
    "medium \<noteq> heaven \<and> medium \<noteq> earth"
  shows "(covered medium \<and> medium \<noteq> heaven \<and> medium \<noteq> earth) \<and> \<not> (\<forall> x. covered x \<longrightarrow> x = heaven \<or> x = earth)"
  using assms by blast

lemma the_will_to_give_being_and_the_will_to_conserve_its_effect_can_have_one_object_without_a_new_divine_approval:
  fixes before after :: "'kind"
    and workExists :: "'kind \<Rightarrow> bool"
    and intention :: "'kind \<Rightarrow> nat"
  assumes "\<not> workExists before"
    "workExists after"
    "intention before = intention after"
  shows "(before \<noteq> after \<and> intention before = intention after) \<and> \<not> (\<forall> x y. \<not> workExists x \<longrightarrow> workExists y \<longrightarrow> intention x \<noteq> intention y)"
  using assms by metis

lemma two_sets_of_three_expressions_can_refer_to_the_same_three_persons_without_using_the_same_expressions:
  fixes initial formed :: "'person \<Rightarrow> 'kind"
    and names :: "'kind \<Rightarrow> 'person"
    and father son spirit :: "'person"
  assumes "\<forall> p. names (initial p) = p"
    "\<forall> p. names (formed p) = p"
    "father \<noteq> son \<and> son \<noteq> spirit"
  shows "(\<forall> p. names (initial p) = names (formed p)) \<and> initial father \<noteq> formed son \<and> initial son \<noteq> formed spirit"
  using assms by metis

lemma the_goodness_of_a_means_for_exposing_land_does_not_make_it_a_primary_work_approved_under_its_own_name:
  fixes means endWork :: "'kind"
    and needed primary explicitlyApproved :: "'kind \<Rightarrow> bool"
  assumes "needed means"
    "\<not> primary means"
    "\<forall> x. explicitlyApproved x \<longrightarrow> primary x"
    "primary endWork"
  shows "(needed means \<and> \<not> explicitlyApproved means \<and> means \<noteq> endWork) \<and> \<not> (\<forall> x. needed x \<longrightarrow> explicitlyApproved x)"
  using assms by metis

lemma both_readings_call_the_day_second_while_only_the_greek_explicitly_approves_its_work_in_genesis_one_eight:
  fixes hebrew greek :: "'kind"
    and callsSecond approvesDirectly :: "'kind \<Rightarrow> bool"
  assumes "callsSecond hebrew \<and> callsSecond greek"
    "\<not> approvesDirectly hebrew \<and> approvesDirectly greek"
  shows "(hebrew \<noteq> greek \<and> callsSecond hebrew \<and> callsSecond greek) \<and> \<not> (\<forall> x y. callsSecond x \<longrightarrow> callsSecond y \<longrightarrow> (approvesDirectly x \<longleftrightarrow> approvesDirectly y))"
  using assms by metis

end
