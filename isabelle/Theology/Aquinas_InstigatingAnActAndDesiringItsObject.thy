theory Aquinas_InstigatingAnActAndDesiringItsObject
  imports Aquinas_TheMeasureOfChoiceAndThePossibilityOfAngelicFault Comparison_Emulation_And_Envy_Disputed
begin

lemma delight_in_someones_performing_a_sin_implies_a_personal_appetite_for_its_object_only_if_both_delights_have_the_same_ground:
  fixes spirit :: "'person"
    and spectacle :: "'kind"
    and pleasedAt desiresPleasure canCommit :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "pleasedAt spirit spectacle"
    "\<forall> p k. pleasedAt p k \<longrightarrow> desiresPleasure p k"
    "\<forall> p k. desiresPleasure p k \<longrightarrow> canCommit p k"
  shows "desiresPleasure spirit spectacle \<and> canCommit spirit spectacle"
  using assms by blast

lemma counting_avarice_anger_and_acedia_as_spiritual_would_admit_each_to_an_angel_if_the_predicate_had_one_unrestricted_sense:
  fixes avarice anger acedia :: "'kind"
    and spiritual possible :: "'kind \<Rightarrow> bool"
  assumes "spiritual avarice \<and> spiritual anger \<and> spiritual acedia"
    "\<forall> k. spiritual k \<longrightarrow> possible k"
  shows "possible avarice \<and> possible anger \<and> possible acedia"
  using assms by blast

lemma the_availability_of_a_capital_vice_implies_each_daughter_in_the_same_subject_only_under_a_transfer_of_availability_to_every_effect:
  fixes pride envy hatred detraction :: "'kind"
    and available :: "'kind \<Rightarrow> bool"
    and givesRise :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "available pride"
    "givesRise pride envy \<and> givesRise envy hatred \<and> givesRise envy detraction"
    "\<forall> x y. available x \<longrightarrow> givesRise x y \<longrightarrow> available y"
  shows "available envy \<and> available hatred \<and> available detraction"
  using assms by blast

lemma augustines_spiritual_instigator_of_bodily_faults_refutes_the_claim_that_a_bodily_subject_is_needed_for_every_work_of_the_flesh:
  fixes devil :: "'person"
    and pride envy drunkenness :: "'kind"
    and body :: "'person \<Rightarrow> bool"
    and incites has :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and paulineFlesh :: "'kind \<Rightarrow> bool"
  assumes "\<not> body devil"
    "has devil pride \<and> has devil envy"
    "incites devil drunkenness \<and> \<not> has devil drunkenness"
    "paulineFlesh envy"
  shows "(has devil pride \<and> incites devil drunkenness) \<and> \<not> (\<forall> x k. incites x k \<longrightarrow> has x k) \<and> \<not> (\<forall> x k. paulineFlesh k \<longrightarrow> has x k \<longrightarrow> body x)"
  using assms by blast

lemma liability_for_each_kind_of_fault_to_which_one_incites_another_extends_beyond_the_objects_one_can_personally_desire:
  fixes spirit :: "'person"
    and bodilyAct :: "'kind"
    and humanFault bodily :: "'kind \<Rightarrow> bool"
    and induces liable desires :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. humanFault k \<longrightarrow> induces spirit k"
    "\<forall> p k. induces p k \<longrightarrow> liable p k"
    "humanFault bodilyAct \<and> bodily bodilyAct"
    "\<forall> k. bodily k \<longrightarrow> \<not> desires spirit k"
  shows "(\<forall> k. humanFault k \<longrightarrow> liable spirit k) \<and> (liable spirit bodilyAct \<and> \<not> desires spirit bodilyAct) \<and> \<not> (\<forall> k. liable spirit k \<longrightarrow> desires spirit k)"
  using assms by blast

lemma a_fault_in_pursuing_a_compatible_spiritual_good_is_pride_when_the_initial_disorder_consists_in_refusing_the_higher_measure:
  fixes firstChoice :: "'kind"
    and spiritual suited refusedRule pride disordered :: "'kind \<Rightarrow> bool"
  assumes "spiritual firstChoice \<and> suited firstChoice"
    "disordered firstChoice"
    "\<forall> x. spiritual x \<longrightarrow> suited x \<longrightarrow> disordered x \<longrightarrow> refusedRule x"
    "\<forall> x. refusedRule x \<longrightarrow> pride x"
  shows "pride firstChoice \<and> (suited firstChoice \<and> refusedRule firstChoice)"
  using assms by blast

lemma another_persons_good_can_become_an_occasion_of_envy_when_a_prior_demand_for_unshared_excellence_makes_it_appear_an_obstacle:
  fixes rebel :: "'person"
    and humanGood :: "'kind"
    and envy :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and obstacle :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and singular :: "'person \<Rightarrow> bool"
    and othersGood grieves :: "'kind \<Rightarrow> bool"
  assumes "envy rebel humanGood"
    "\<forall> p k. envy p k \<longrightarrow> obstacle k p"
    "\<forall> p. obstacle humanGood p \<longrightarrow> singular p"
    "othersGood humanGood"
    "\<forall> k. obstacle k rebel \<longrightarrow> grieves k"
  shows "singular rebel \<and> (\<exists> k. othersGood k \<and> grieves k)"
  proof -
    have s: "singular rebel" using envy_depends_on_the_desire_for_singular_excellence[where a=rebel and goodOfOther=humanGood and envies=envy and seenAsObstacle=obstacle and wantsSingularRank=singular, OF assms(1,2,3)] .
    have o: "obstacle humanGood rebel" using assms(1,2) by blast
    have h: "\<exists>k. othersGood k \<and> grieves k" using one_good_can_belong_to_a_neighbor_and_occasion_sorrow_under_an_appraisal_of_comparative_loss[where neighborGood=othersGood and seemsToReduceStanding="\<lambda>k. obstacle k rebel" and occasionsSorrow=grieves and honor=humanGood, OF assms(4) o assms(5)] .
    show ?thesis using s h by blast
  qed

lemma envy_can_explain_pleasure_at_a_persons_sin_without_attraction_to_the_bodily_pleasure_the_person_seeks:
  fixes humanSin :: "'kind"
    and harms welcomed bodily desiredAsPleasure :: "'kind \<Rightarrow> bool"
  assumes "harms humanSin"
    "bodily humanSin"
    "\<forall> k. harms k \<longrightarrow> welcomed k"
    "\<forall> k. bodily k \<longrightarrow> \<not> desiredAsPleasure k"
  shows "(welcomed humanSin \<and> \<not> desiredAsPleasure humanSin) \<and> \<not> (\<forall> k. welcomed k \<longrightarrow> desiredAsPleasure k)"
  using assms by blast

lemma avarice_extended_to_every_created_good_can_describe_spiritual_pride_while_avarice_about_monetary_goods_lacks_its_proper_object:
  fixes rank :: "'kind"
    and monetizable created excessive strictAvarice broadAvarice pride :: "'kind \<Rightarrow> bool"
  assumes "created rank \<and> \<not> monetizable rank"
    "excessive rank \<and> pride rank"
    "\<forall> k. strictAvarice k \<longrightarrow> monetizable k"
    "\<forall> k. created k \<longrightarrow> excessive k \<longrightarrow> broadAvarice k"
  shows "(pride rank \<and> broadAvarice rank) \<and> \<not> strictAvarice rank \<and> \<not> (\<forall> k. broadAvarice k \<longrightarrow> strictAvarice k)"
  using assms by blast

lemma resistance_to_anothers_good_can_belong_to_spiritual_will_while_passionate_anger_and_weariness_from_bodily_work_are_excluded:
  fixes spirit :: "'person"
    and passion toil anger acedia resists enviousWill :: "'person \<Rightarrow> bool"
  assumes "\<not> passion spirit \<and> \<not> toil spirit"
    "\<forall> p. anger p \<longrightarrow> passion p"
    "\<forall> p. acedia p \<longrightarrow> toil p"
    "resists spirit"
    "\<forall> p. resists p \<longrightarrow> enviousWill p"
  shows "(\<not> anger spirit \<and> \<not> acedia spirit) \<and> enviousWill spirit"
  using assms by blast

lemma an_effect_of_envy_can_be_included_under_its_motive_without_positing_a_third_independent_spiritual_root:
  fixes delight :: "'kind"
    and fromEnvy fromPride derivative independentRoot :: "'kind \<Rightarrow> bool"
  assumes "fromEnvy delight"
    "\<forall> k. derivative k \<longrightarrow> fromEnvy k \<or> fromPride k"
    "\<forall> k. (fromEnvy k \<or> fromPride k) \<longrightarrow> \<not> independentRoot k"
  shows "\<not> independentRoot delight \<and> (\<forall> k. derivative k \<longrightarrow> \<not> independentRoot k)"
  using assms by blast

end
