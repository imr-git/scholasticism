theory Wealth_As_Instrument_And_The_Range_Of_Pauls_Warning
  imports Lombard_Counting_Faults_And_Final_Impenitence_Arguments Moral_Capital_Vices The_Powers_Of_Transmission_And_The_Sense_Of_Touch
begin

lemma the_argument_from_liberality_depends_on_transferring_the_rank_of_a_virtue_to_its_opposite:
  fixes greed liberality :: "'h"
    and opposite :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and rootVirtue rootVice :: "'h \<Rightarrow> bool"
  assumes "opposite greed liberality"
    "\<forall> x y. opposite x y \<longrightarrow> rootVice x \<longrightarrow> rootVirtue y"
    "\<not> rootVirtue liberality"
  shows "\<not> rootVice greed"
  using assms by blast

lemma different_objects_of_the_two_appetites_allow_charity_to_root_virtues_and_wealth_to_facilitate_faults_without_making_liberality_the_root_of_virtues:
  fixes charity liberality greed :: "'h"
    and lovesImmutable disposesToVirtue commandsResources facilitatesFault :: "'h \<Rightarrow> bool"
  assumes "lovesImmutable charity"
    "\<forall> h. lovesImmutable h \<longrightarrow> disposesToVirtue h"
    "commandsResources greed"
    "\<forall> h. commandsResources h \<longrightarrow> facilitatesFault h"
    "\<not> disposesToVirtue liberality"
  shows "(disposesToVirtue charity \<and> facilitatesFault greed) \<and> \<not> disposesToVirtue liberality"
  using assms by blast

lemma desire_for_money_can_have_a_prior_explanation_in_the_end_for_which_the_person_expects_to_use_it:
  fixes wealth endGood :: "'g"
    and forSake explainedBy :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and finalEnd :: "'g \<Rightarrow> bool"
  assumes "forSake wealth endGood"
    "\<forall> x y. forSake x y \<longrightarrow> explainedBy x y"
    "\<forall> x y. forSake x y \<longrightarrow> \<not> finalEnd x"
  shows "explainedBy wealth endGood \<and> \<not> finalEnd wealth"
  using assms by blast

lemma two_different_ends_can_make_money_a_more_versatile_means_than_a_single_good_while_it_remains_wanted_for_something_further:
  fixes money particular :: "'g"
    and first second :: "'e"
    and serves :: "'g \<Rightarrow> 'e \<Rightarrow> bool"
    and soughtAsLast :: "'g \<Rightarrow> bool"
  assumes "serves particular first \<and> serves money first"
    "serves money second \<and> \<not> serves particular second"
    "\<forall> e. serves particular e \<longrightarrow> serves money e"
    "\<not> soughtAsLast money"
  shows "(\<forall> e. serves particular e \<longrightarrow> serves money e) \<and> (\<exists> e. serves money e \<and> \<not> serves particular e) \<and> first \<noteq> second \<and> \<not> soughtAsLast money"
  using assms by blast

lemma the_cases_of_ambition_and_gluttony_refute_a_claim_that_in_no_person_could_another_vice_explain_the_desire_for_money:
  fixes ambitious glutton :: "'p"
    and status excess money :: "'v"
    and explains :: "'p \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "explains ambitious status money"
    "explains glutton excess money"
    "status \<noteq> money \<and> excess \<noteq> money"
  shows "(\<exists> p v. explains p v money \<and> v \<noteq> money) \<and> \<not> (\<forall> p v. explains p v money \<longrightarrow> v = money)"
  using assms by blast

lemma opposed_motives_in_different_people_allow_an_exception_to_the_usual_order_without_reversing_the_usual_order_for_everyone:
  fixes ambitious acquisitive :: "'p"
    and pride greed :: "'v"
    and origin :: "'p \<Rightarrow> 'v \<Rightarrow> 'v \<Rightarrow> bool"
    and frequent :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "origin ambitious pride greed"
    "origin acquisitive greed pride"
    "\<not> origin ambitious greed pride"
    "frequent greed pride"
  shows "((\<exists> p. origin p pride greed) \<and> (\<exists> p. origin p greed pride) \<and> ambitious \<noteq> acquisitive) \<and> frequent greed pride \<and> \<not> (\<forall> p. origin p greed pride)"
proof -
 note r = opposite_motivations_supply_distinct_witnesses_to_each_root_claim[where a=ambitious and b=acquisitive and pride=pride and greed=greed and origin=origin, OF assms(1-3)]
 from r assms(3,4) show ?thesis by blast
qed

lemma pauls_warning_to_those_who_want_to_be_rich_supplies_a_monetary_instance_of_the_root_named_in_the_following_verse:
  fixes seeker :: "'p"
    and wantsRiches lovesMoney entersTemptation :: "'p \<Rightarrow> bool"
  assumes "wantsRiches seeker"
    "\<forall> p. wantsRiches p \<longrightarrow> lovesMoney p"
    "\<forall> p. wantsRiches p \<longrightarrow> entersTemptation p"
  shows "(lovesMoney seeker \<and> entersTemptation seeker) \<and> (\<exists> p. lovesMoney p \<and> entersTemptation p)"
  using assms by blast

lemma the_object_which_money_can_procure_for_each_kind_of_fault_explains_instrumental_generality_without_making_the_desire_for_money_the_genus_of_every_fault:
  fixes otherAct :: "'a"
    and objectOf :: "'k \<Rightarrow> 'g"
    and accessible :: "'g \<Rightarrow> bool"
    and facilitated :: "'k \<Rightarrow> bool"
    and disordered lovesMoney :: "'a \<Rightarrow> bool"
  assumes "\<forall> k. accessible (objectOf k)"
    "\<forall> k. accessible (objectOf k) \<longrightarrow> facilitated k"
    "disordered otherAct \<and> \<not> lovesMoney otherAct"
  shows "(\<forall> k. facilitated k) \<and> \<not> (\<forall> a. disordered a \<longrightarrow> lovesMoney a)"
proof -
 note h = wealth_can_be_a_general_enabling_condition[where objectOf=objectOf and accessible=accessible and facilitated=facilitated, OF assms(1,2)]
 from h assms(3) show ?thesis by blast
qed

end
