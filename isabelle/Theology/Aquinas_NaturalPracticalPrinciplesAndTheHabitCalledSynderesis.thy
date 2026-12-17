theory Aquinas_NaturalPracticalPrinciplesAndTheHabitCalledSynderesis
  imports Aquinas_OneIntellectualPowerInContemplationAndPracticalDirection Lombard_Ends_And_Elicited_Acts_Arguments
begin

lemma the_eagles_office_in_jeromes_report_corrects_the_other_three_and_does_not_settle_the_metaphysical_genus_of_the_fourth:
  fixes eagle human lion calf :: "'person"
    and role :: "'person \<Rightarrow> 'kind"
    and corrects :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "corrects eagle human \<and> corrects eagle lion \<and> corrects eagle calf"
    "\<forall> x y. corrects x y \<longrightarrow> role x \<noteq> role y"
  shows "(eagle \<noteq> human \<and> eagle \<noteq> lion \<and> eagle \<noteq> calf) \<and> (\<forall> x. corrects eagle x \<longrightarrow> role eagle \<noteq> role x)"
  using assms by metis

lemma cains_retained_awareness_of_a_good_and_the_failure_of_that_good_to_direct_conduct_can_be_affirmed_together:
  fixes spark rival :: "'person"
    and before after :: "'kind"
    and inclines governs effective :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and aided aware :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. inclines spark t"
    "governs rival before"
    "\<forall> t. governs rival t \<longrightarrow> \<not> effective spark t"
    "aided after"
    "\<forall> t. aided t \<longrightarrow> effective spark t"
    "\<forall> t. aided t \<longrightarrow> \<not> effective rival t"
    "\<forall> t. inclines spark t \<longrightarrow> aware t"
  shows "(aware before \<and> \<not> effective spark before) \<and> before \<noteq> after \<and> \<not> (\<forall> t. aware t \<longrightarrow> effective spark t)"
  proof -
  note h = cains_surviving_spark_in_the_reported_two_motion_account_can_will_good_before_it_effectively_directs_conduct[where spark=spark and rival=rival and before=before and after=after and inclines=inclines and governs=governs and effective=effective and aided=aided, OF assms(1-6)]
  show ?thesis using h assms(7) by blast
qed

lemma contrary_inclinations_toward_one_proposed_action_do_not_by_themselves_make_sensuality_and_synderesis_two_species_of_power:
  fixes protest attraction :: "'person"
    and course :: "'kind"
    and approves :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> approves protest course \<and> approves attraction course"
  shows "protest \<noteq> attraction \<and> (\<exists> x. approves attraction x \<and> \<not> approves protest x)"
  using assms by metis

lemma shared_unchanging_rules_can_be_consulted_by_two_minds_without_making_the_two_powers_numerically_one:
  fixes first second :: "'person"
    and rule :: "'kind"
    and considers :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and fixed :: "'kind \<Rightarrow> bool"
  assumes "considers first rule \<and> considers second rule"
    "fixed rule"
    "first \<noteq> second"
  shows "(\<exists> k. fixed k \<and> considers first k \<and> considers second k) \<and> \<not> (\<forall> x y k. fixed k \<longrightarrow> considers x k \<longrightarrow> considers y k \<longrightarrow> x = y)"
  using assms by blast

lemma a_habit_ordered_only_to_the_good_lacks_the_open_to_contraries_character_of_a_rational_power_as_such:
  fixes synderesis :: "'person"
    and good bad :: "'kind"
    and power rational :: "'person \<Rightarrow> bool"
    and tends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "power synderesis \<longrightarrow> rational synderesis"
    "\<forall> p. rational p \<longrightarrow> tends p good \<and> tends p bad"
    "tends synderesis good \<and> \<not> tends synderesis bad"
  shows "\<not> power synderesis \<and> tends synderesis good"
  using assms by blast

lemma naturally_known_first_principles_can_underwrite_a_practical_deduction_without_a_second_reasoning_power:
  fixes first conclusion :: "'person"
    and practicalStep :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and warranted :: "'person \<Rightarrow> bool"
  assumes "reasoning_chain79 practicalStep first conclusion"
    "warranted first"
    "\<forall> x y. practicalStep x y \<longrightarrow> warranted x \<longrightarrow> warranted y"
  shows "warranted first \<and> warranted conclusion"
  proof -
  note h = a_sequence_of_valid_steps_from_an_understood_principle_preserves_truth_at_the_conclusion[where principle=first and conclusion=conclusion and step=practicalStep and holds=warranted, OF assms]
  show ?thesis using h assms by blast
qed

lemma being_a_natural_habit_of_practical_principles_rules_out_both_a_higher_power_and_identity_with_reason_as_a_power:
  fixes synderesis principles reason :: "'kind"
    and graspedBy :: "'kind \<Rightarrow> 'kind"
    and naturalHabit power :: "'kind \<Rightarrow> bool"
  assumes "graspedBy principles = synderesis"
    "naturalHabit (graspedBy principles)"
    "\<forall> x. naturalHabit x \<longrightarrow> \<not> power x"
    "power reason"
  shows "(naturalHabit synderesis \<and> \<not> power synderesis) \<and> synderesis \<noteq> reason"
  proof -
  note h = synderesis_is_the_habit_of_practical_first_principles[where synderesis=synderesis and firstPractical=principles and graspedBy=graspedBy and naturalHabit=naturalHabit and power=power, OF assms(1-3)]
  show ?thesis using h assms by metis
qed

lemma an_admonition_and_a_different_intellectual_act_may_differ_in_office_despite_their_single_faculty:
  fixes correcting considering :: "'person"
    and faculty :: "'person \<Rightarrow> 'kind"
    and rebukes :: "'person \<Rightarrow> bool"
  assumes "rebukes correcting \<and> \<not> rebukes considering"
    "faculty correcting = faculty considering"
  shows "(correcting \<noteq> considering \<and> faculty correcting = faculty considering) \<and> \<not> (\<forall> x y. faculty x = faculty y \<longrightarrow> (rebukes x \<longleftrightarrow> rebukes y))"
  using assms by metis

lemma an_opposition_between_the_directions_of_two_acts_is_compatible_with_a_difference_of_genus_between_their_principles:
  fixes sensuality synderesis :: "'person"
    and course :: "'kind"
    and urges :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and power habit :: "'person \<Rightarrow> bool"
  assumes "urges sensuality course \<and> \<not> urges synderesis course"
    "power sensuality"
    "habit synderesis"
    "\<forall> x. habit x \<longrightarrow> \<not> power x"
  shows "(urges sensuality course \<and> \<not> urges synderesis course) \<and> (power sensuality \<and> \<not> power synderesis) \<and> sensuality \<noteq> synderesis"
  using assms by metis

lemma soundness_of_a_practical_first_principle_does_not_guarantee_the_truth_of_a_judgment_using_a_mistaken_minor_premise:
  fixes deed :: "'kind"
    and unjust appearsJust licit :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. unjust x \<longrightarrow> \<not> licit x"
    "unjust deed"
    "appearsJust deed"
  shows "(unjust deed \<and> appearsJust deed \<and> \<not> licit deed) \<and> \<not> (\<forall> x. appearsJust x \<longrightarrow> licit x)"
  using assms by blast

end
