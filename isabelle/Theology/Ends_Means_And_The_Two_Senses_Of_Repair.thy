theory Ends_Means_And_The_Two_Senses_Of_Repair
  imports Moral_Venial_Mortal Lombard_Ends_Of_Love_Arguments Ezekiel_And_Augustine_On_Anothers_Fault
begin

lemma augustines_definition_entails_that_every_sin_is_mortal_if_both_predicates_are_taken_in_the_strict_sense_of_contravening_a_command:
  fixes fault against mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. fault a \<longrightarrow> against a"
    "\<forall> a. against a \<longrightarrow> mortal a"
  shows "\<forall> a. fault a \<longrightarrow> mortal a"
  using assms by blast

lemma a_failure_to_observe_the_intended_measure_can_fall_under_the_name_of_fault_without_violating_a_binding_command:
  fixes excess :: "'a"
    and missesMeasure faulty prohibited :: "'a \<Rightarrow> bool"
  assumes "missesMeasure excess"
    "\<forall> a. missesMeasure a \<longrightarrow> faulty a"
    "\<not> prohibited excess"
  shows "(faulty excess \<and> \<not> prohibited excess) \<and> \<not> (\<forall> a. faulty a \<longrightarrow> prohibited a)"
  using assms by blast

lemma the_inference_from_a_lack_of_actual_reference_to_glory_requires_the_pauline_precept_to_bind_at_every_instant_of_every_act:
  fixes meal :: "'a"
    and required refers breaches :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. required a"
    "\<not> refers meal"
    "\<forall> a. required a \<longrightarrow> \<not> refers a \<longrightarrow> breaches a"
  shows "breaches meal"
  using assms by blast

lemma an_affirmative_precept_can_bind_the_agent_while_an_omission_is_culpable_only_at_the_time_its_performance_is_due:
  fixes ordinary :: "'t"
    and due actual habitual breach :: "'t \<Rightarrow> bool"
  assumes "\<not> due ordinary"
    "habitual ordinary \<and> \<not> actual ordinary"
    "\<forall> t. breach t \<longrightarrow> due t"
  shows "(habitual ordinary \<and> \<not> actual ordinary \<and> \<not> breach ordinary) \<and> \<not> (\<forall> t. \<not> actual t \<longrightarrow> breach t)"
  using assms by blast

lemma the_objection_from_use_and_enjoyment_requires_every_use_to_involve_an_actual_reference_to_the_final_good:
  fixes temporal :: "'g"
    and uses enjoys actual :: "'g \<Rightarrow> bool"
  assumes "uses temporal \<or> enjoys temporal"
    "\<forall> g. uses g \<longrightarrow> actual g"
    "\<not> actual temporal"
  shows "enjoys temporal"
  using assms by blast

lemma a_pleasing_temporal_good_can_remain_a_means_in_habitual_intention_even_when_no_present_act_of_referring_it_is_made:
  fixes means endGood :: "'g"
    and delights enjoys actual :: "'g \<Rightarrow> bool"
    and habitual :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "delights means"
    "habitual means endGood"
    "endGood \<noteq> means"
    "\<forall> a b. enjoys a \<longrightarrow> habitual a b \<longrightarrow> b = a"
    "\<not> actual means"
  shows "(delights means \<and> \<not> enjoys means \<and> \<not> actual means) \<and> \<not> (\<forall> g. delights g \<longrightarrow> enjoys g)"
proof -
 note h = pleasant_means_can_lack_proper_enjoyment[where means=means and finalGood=endGood and delights=delights and properlyEnjoys=enjoys and referred=habitual, OF assms(1-4)]
 from h assms(5) show ?thesis by blast
qed

lemma approach_to_a_created_good_implies_departure_from_the_unchangeable_good_only_if_the_two_are_opposed_termini:
  fixes created finalGood :: "'g"
    and toward away :: "'g \<Rightarrow> bool"
    and opposed :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "toward created"
    "opposed created finalGood"
    "\<forall> x y. toward x \<longrightarrow> opposed x y \<longrightarrow> away y"
  shows "away finalGood"
  using assms by blast

lemma pursuit_of_a_means_to_an_end_excludes_treating_it_as_the_rival_terminus_under_that_description:
  fixes finiteGood endGood :: "'g"
    and meansTo rival :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and terminates :: "'g \<Rightarrow> bool"
  assumes "meansTo finiteGood endGood"
    "\<forall> x y. meansTo x y \<longrightarrow> \<not> terminates x"
    "\<forall> x y. rival x y \<longrightarrow> terminates x"
  shows "(meansTo finiteGood endGood \<and> \<not> rival finiteGood endGood) \<and> \<not> (\<forall> x y. meansTo x y \<longrightarrow> rival x y)"
  using assms by blast

lemma augustines_person_free_from_crime_but_still_needing_remission_witnesses_a_fault_distinct_from_condemnable_crime:
  fixes justPerson :: "'p"
    and fault criminal needsPardon :: "'p \<Rightarrow> bool"
  assumes "\<not> criminal justPerson"
    "fault justPerson"
    "\<forall> p. fault p \<longrightarrow> needsPardon p"
  shows "(needsPardon justPerson \<and> \<not> criminal justPerson) \<and> \<not> (\<forall> p. fault p \<longrightarrow> criminal p)"
  using assms by blast

lemma the_principle_by_which_repair_is_possible_distinguishes_two_faults_while_divine_power_can_repair_either:
  fixes grave light :: "'a"
    and loses internally divinely :: "'a \<Rightarrow> bool"
  assumes "loses grave"
    "\<forall> a. loses a \<longrightarrow> \<not> internally a"
    "divinely grave"
    "internally light \<and> divinely light"
  shows "(\<not> internally grave \<and> divinely grave) \<and> (internally light \<and> divinely light) \<and> grave \<noteq> light"
proof -
 note h = reparability_is_relative_to_an_internal_principle[where losesEnd=loses and internallyReparable=internally and divinelyReparable=divinely and a=grave, OF assms(1-3)]
 from h assms(4) show ?thesis by blast
qed

end
