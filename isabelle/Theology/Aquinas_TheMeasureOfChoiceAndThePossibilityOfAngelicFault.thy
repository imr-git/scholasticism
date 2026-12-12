theory Aquinas_TheMeasureOfChoiceAndThePossibilityOfAngelicFault
  imports Aquinas_TheDeterminateDegreeOfVisionAndJoyInAnothersGood
begin

lemma ruling_out_potency_for_substantial_being_excludes_every_privation_only_if_every_relevant_potency_is_substantial:
  fixes angel :: "'person"
    and substance :: "'kind"
    and potential deprived :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> potential angel substance"
    "\<forall> x r. deprived x r \<longrightarrow> potential x r"
    "\<forall> r. potential angel r \<longrightarrow> r = substance"
  shows "\<forall> r. \<not> deprived angel r"
  using assms by metis

lemma a_higher_nature_would_be_exempt_from_fault_if_immunity_to_every_kind_of_evil_passed_up_the_order_of_dignity:
  fixes angel heaven :: "'person"
    and fault :: "'kind"
    and outranks :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and exposed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "outranks angel heaven"
    "\<forall> k. \<not> exposed heaven k"
    "\<forall> x y k. outranks x y \<longrightarrow> exposed x k \<longrightarrow> exposed y k"
  shows "\<not> exposed angel fault"
  using assms by blast

lemma a_permanent_natural_love_would_exclude_every_fault_if_every_voluntary_choice_expressed_that_love_in_its_due_order:
  fixes angel :: "'person"
    and lovesPrinciple :: "'person \<Rightarrow> bool"
    and chooses expressesLove wrong :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "lovesPrinciple angel"
    "\<forall> p x. lovesPrinciple p \<longrightarrow> chooses p x \<longrightarrow> expressesLove p x"
    "\<forall> p x. expressesLove p x \<longrightarrow> \<not> wrong p x"
  shows "\<forall> x. chooses angel x \<longrightarrow> \<not> wrong angel x"
  using assms by blast

lemma truth_about_every_chosen_object_excludes_fault_only_if_the_intrinsic_goodness_of_the_object_settles_the_rectitude_of_choosing_it:
  fixes chosen seemsGood good rightChoice :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. chosen x \<longrightarrow> seemsGood x"
    "\<forall> x. seemsGood x \<longrightarrow> good x"
    "\<forall> x. chosen x \<longrightarrow> good x \<longrightarrow> rightChoice x"
  shows "\<forall> x. chosen x \<longrightarrow> good x \<and> rightChoice x"
  using assms by blast

lemma a_report_of_fault_in_some_angels_excludes_the_impossibility_of_angelic_fault_without_attributing_it_to_every_angel:
  fixes fallen faithful :: "'person"
    and angel initiallyGood fault preserved canFall :: "'person \<Rightarrow> bool"
  assumes "angel fallen \<and> angel faithful"
    "\<forall> p. angel p \<longrightarrow> initiallyGood p"
    "fault fallen \<and> preserved faithful"
    "\<forall> p. preserved p \<longrightarrow> \<not> fault p"
    "\<forall> p. fault p \<longrightarrow> canFall p"
  shows "(initiallyGood fallen \<and> canFall fallen) \<and> \<not> (\<forall> p. angel p \<longrightarrow> \<not> canFall p) \<and> \<not> (\<forall> p. angel p \<longrightarrow> fault p)"
  using assms by blast

lemma the_hand_can_make_a_crooked_cut_against_a_separate_standard_although_it_measures_every_cut_correctly_when_it_is_itself_the_rule:
  fixes cut :: "'kind"
    and hand standard :: "'kind \<Rightarrow> nat"
    and correct :: "('kind \<Rightarrow> nat) \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> rule k. correct rule k \<longleftrightarrow> hand k = rule k"
    "hand cut \<noteq> standard cut"
  shows "(\<forall> k. correct hand k) \<and> \<not> correct standard cut \<and> hand \<noteq> standard"
  using assms by auto

lemma a_will_measured_by_a_higher_end_lacks_natural_indefectibility_although_a_gift_can_secure_its_rectitude:
  fixes angel god :: "'person"
    and ownRule selfMeasured naturallySecure cannotSin grace :: "'person \<Rightarrow> bool"
  assumes "\<not> ownRule angel"
    "ownRule god"
    "\<forall> p. naturallySecure p \<longrightarrow> selfMeasured p"
    "\<forall> p. selfMeasured p \<longrightarrow> ownRule p"
    "\<forall> p. cannotSin p \<longrightarrow> naturallySecure p \<or> grace p"
  shows "\<not> naturallySecure angel \<and> angel \<noteq> god \<and> (cannotSin angel \<longrightarrow> grace angel)"
  proof -
    have n: "\<not> naturallySecure angel" using a_created_will_has_a_rule_beyond_itself[where angel=angel and identicalToRule=ownRule and whollySelfMeasured=selfMeasured and naturallyIndefectible=naturallySecure, OF assms(3,4,1)] .
    show ?thesis using n assms(1,2,5) by metis
  qed

lemma potency_for_two_intellectual_directions_does_not_require_potency_for_substantial_loss:
  fixes toward aside :: "'kind"
    and available conforms :: "'kind \<Rightarrow> bool"
    and losesBeing :: "bool"
  assumes "\<not> losesBeing"
    "available toward \<and> available aside"
    "conforms toward \<and> \<not> conforms aside"
  shows "(\<not> losesBeing \<and> (\<exists> k. available k \<and> \<not> conforms k)) \<and> toward \<noteq> aside"
  using assms by metis

lemma the_angel_has_a_kind_of_operation_missing_from_the_heavenly_body_so_the_bodys_regular_motion_does_not_settle_every_free_choice:
  fixes angel heaven :: "'person"
    and choice :: "'kind"
    and performs natural regular :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x. performs heaven x \<longrightarrow> natural heaven x"
    "\<forall> p x. natural p x \<longrightarrow> regular p x"
    "performs angel choice \<and> \<not> regular angel choice"
  shows "(\<forall> x. performs heaven x \<longrightarrow> regular heaven x) \<and> (\<not> natural angel choice \<and> \<not> (\<forall> p x. performs p x \<longrightarrow> regular p x))"
  using assms by blast

lemma natural_love_for_the_giver_of_being_can_endure_in_the_creature_who_turns_away_from_the_graced_end:
  fixes god angel :: "'person"
    and being vision :: "'kind"
    and supplies withinNature :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and natural supernatural :: "'kind \<Rightarrow> bool"
    and lovesPrinciple :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and refuses :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "supplies god being \<and> supplies god vision"
    "natural being \<and> supernatural vision"
    "\<forall> x g. supernatural g \<longrightarrow> \<not> withinNature x g"
    "\<forall> x. supplies god being \<longrightarrow> lovesPrinciple x god"
    "refuses angel vision"
  shows "(lovesPrinciple angel god \<and> refuses angel vision) \<and> \<not> withinNature angel vision \<and> \<not> (\<forall> x. lovesPrinciple x god \<longrightarrow> \<not> refuses x vision)"
  using two_goods_from_one_divine_source_do_not_put_the_vision_of_that_source_within_the_angels_natural_power[where god=god and angel=angel and being=being and vision=vision and supplies=supplies and withinNature=withinNature and natural=natural and supernatural=supernatural and lovesPrinciple=lovesPrinciple, OF assms(1,2,3,4)] assms(5) by blast

lemma a_true_general_judgment_can_coexist_with_an_erroneous_particular_judgment_in_the_human_example:
  fixes general particular :: "'kind"
    and affirms correct :: "'kind \<Rightarrow> bool"
    and passion oldHabit distortedFirst :: "bool"
  assumes "affirms general \<and> correct general"
    "affirms particular \<and> \<not> correct particular"
    "distortedFirst \<longrightarrow> passion \<or> oldHabit"
    "\<not> passion \<and> \<not> oldHabit"
  shows "(general \<noteq> particular \<and> (\<exists> p. affirms p \<and> \<not> correct p)) \<and> \<not> distortedFirst"
  using assms by metis

lemma choosing_a_genuine_good_without_attending_to_its_due_rule_can_be_a_fault_of_choice_without_an_antecedent_false_belief:
  fixes prayer ownGood :: "'kind"
    and good chosen due considers priorFalse wrong :: "'kind \<Rightarrow> bool"
  assumes "good prayer \<and> good ownGood"
    "chosen prayer \<and> chosen ownGood"
    "due prayer \<and> due ownGood"
    "\<not> considers prayer \<and> \<not> considers ownGood"
    "\<not> priorFalse ownGood"
    "\<forall> x. chosen x \<longrightarrow> due x \<longrightarrow> \<not> considers x \<longrightarrow> wrong x"
  shows "(good prayer \<and> wrong prayer) \<and> (good ownGood \<and> wrong ownGood \<and> \<not> priorFalse ownGood) \<and> \<not> (\<forall> x. good x \<longrightarrow> chosen x \<longrightarrow> \<not> wrong x)"
  using assms by blast

end
