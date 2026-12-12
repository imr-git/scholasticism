theory Aquinas_TheApprehendedObjectAndTheDifferenceBetweenTwoAppetites
  imports Aquinas_NaturalInclinationAndTheGoodsAnAnimalApprehends
begin

lemma the_same_piece_of_food_can_be_apprehended_in_two_ways_while_remaining_one_thing:
  fixes taste counsel :: "'person"
    and fruit :: "'kind"
    and object aspect :: "'person \<Rightarrow> 'kind"
  assumes "object taste = fruit \<and> object counsel = fruit"
    "aspect taste \<noteq> aspect counsel"
  shows "(object taste = object counsel \<and> taste \<noteq> counsel) \<and> \<not> (\<forall> x y. object x = object y \<longrightarrow> aspect x = aspect y)"
  by (rule knowing_a_thing_and_desiring_it_can_share_their_material_object_with_different_formal_aspects[where knowledge=taste and desire=counsel and fruit=fruit and material=object and aspect=aspect, OF assms])

lemma a_desire_directed_to_an_individual_thing_can_apply_a_reason_that_also_reaches_another_individual:
  fixes chosen other :: "'kind"
    and reason endOfDesire :: "'kind \<Rightarrow> bool"
  assumes "endOfDesire chosen"
    "reason chosen \<and> reason other"
    "chosen \<noteq> other"
  shows "(endOfDesire chosen \<and> reason chosen) \<and> \<not> (\<forall> k. reason k \<longrightarrow> k = chosen)"
  using assms by metis

lemma two_ways_of_directing_motion_can_share_the_same_bodily_instrument:
  fixes wish urge :: "'person"
    and legs :: "'kind"
    and directs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "directs wish legs"
    "directs urge legs"
    "wish \<noteq> urge"
  shows "(\<exists> k. directs wish k \<and> directs urge k) \<and> \<not> (\<forall> x y k. directs x k \<longrightarrow> directs y k \<longrightarrow> x = y)"
  using assms by blast

lemma the_higher_appetites_natural_authority_can_coexist_with_a_particular_case_in_which_the_lower_prevails:
  fixes wish urge :: "'person"
    and deliberate weak :: "'kind"
    and authority :: "'person \<Rightarrow> nat"
    and moves :: "'kind \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "authority urge < authority wish"
    "moves deliberate wish urge \<and> moves weak urge wish"
    "\<not> moves weak wish urge"
  shows "(wish \<noteq> urge \<and> moves deliberate wish urge \<and> moves weak urge wish) \<and> \<not> (\<forall> k. moves k wish urge)"
  using assms by auto

lemma the_object_of_desire_can_move_appetite_without_being_changed_by_the_animals_locomotion:
  fixes good appetite animal :: "'person"
    and initiates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and changed :: "'person \<Rightarrow> bool"
  assumes "\<not> changed good"
    "initiates good appetite \<and> changed appetite"
    "initiates appetite animal \<and> changed animal"
  shows "(\<exists> x. initiates good x \<and> changed x \<and> initiates x animal) \<and> good \<noteq> appetite \<and> good \<noteq> animal"
  using assms by metis

lemma the_two_kinds_of_apprehended_mover_individuate_passive_appetites_under_the_proportion_to_their_own_active_principle:
  fixes will urge :: "'person"
    and intelligible sensible fruit :: "'kind"
    and motive endOfAct :: "'person \<Rightarrow> 'kind"
  assumes "motive will = intelligible"
    "motive urge = sensible"
    "intelligible \<noteq> sensible"
    "endOfAct will = fruit \<and> endOfAct urge = fruit"
  shows "will \<noteq> urge \<and> endOfAct will = endOfAct urge"
  proof -
  note h = intellectual_and_sensory_appetite_have_different_movers[where will=will and senseAppetite=urge and universal=intelligible and particular=sensible and motiveKind=motive, OF assms(1-3)]
  show ?thesis using h assms by metis
qed

lemma the_absence_of_apprehension_excludes_an_objects_actually_moving_the_elicited_appetite:
  fixes before after :: "'person"
    and food :: "'kind"
    and present apprehended moves :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "present before food \<and> \<not> apprehended before food"
    "moves after food"
    "\<forall> t x. moves t x \<longrightarrow> apprehended t x"
  shows "(\<not> moves before food \<and> apprehended after food) \<and> \<not> (\<forall> t x. present t x \<longrightarrow> moves t x)"
  using assms by blast

lemma opposition_to_a_class_of_acts_or_agents_can_apply_to_two_individuals_under_one_reason:
  fixes first second :: "'person"
    and fallsUnder disapproved :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. fallsUnder x \<longrightarrow> disapproved x"
    "fallsUnder first \<and> fallsUnder second"
    "first \<noteq> second"
  shows "(disapproved first \<and> disapproved second) \<and> \<not> (\<forall> x. fallsUnder x \<longrightarrow> x = first)"
  using assms by metis

lemma the_intellectual_desire_for_knowledge_can_reach_a_good_which_no_sense_presents_as_such:
  fixes knowledge :: "'kind"
    and rational sensory presentedToSense :: "'kind \<Rightarrow> bool"
  assumes "rational knowledge"
    "\<not> presentedToSense knowledge"
    "\<forall> x. sensory x \<longrightarrow> presentedToSense x"
  shows "(rational knowledge \<and> \<not> sensory knowledge) \<and> \<not> (\<forall> x. rational x \<longrightarrow> sensory x)"
  using assms by blast

lemma a_universal_practical_rule_reaches_this_occasion_only_through_the_judgment_that_it_falls_under_the_rule:
  fixes agent :: "'person"
    and deed :: "'kind"
    and hasRole :: "'person \<Rightarrow> bool"
    and appropriate :: "'kind \<Rightarrow> bool"
    and directs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and executedVia :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p k. hasRole p \<longrightarrow> appropriate k \<longrightarrow> directs p k"
    "hasRole agent \<and> appropriate deed"
    "\<forall> p k. directs p k \<longrightarrow> executedVia p k"
  shows "directs agent deed \<and> executedVia agent deed"
  using assms by blast

end
