theory Aquinas_TheNaturalActWithinTheActOfBeatitude
  imports Aquinas_TheBuildersDesignTheRecipientsCapacityAndTheDegreesOfGlory
begin

lemma the_pauline_passing_away_of_the_partial_removes_natural_knowledge_and_love_only_if_both_belong_to_the_opposed_partial_mode:
  fixes knowing loving :: "'kind"
    and inPart remains :: "'kind \<Rightarrow> bool"
  assumes "inPart knowing \<and> inPart loving"
    "\<forall> k. inPart k \<longrightarrow> \<not> remains k"
  shows "\<not> remains knowing \<and> \<not> remains loving"
  using assms by blast

lemma the_sufficiency_of_one_operation_renders_a_second_superfluous_only_if_the_first_can_exist_independently_of_the_second:
  fixes vision naturalAct :: "'kind"
    and sufficientAct :: "'kind \<Rightarrow> bool"
    and independent superfluousAlongside :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sufficientAct vision"
    "independent vision naturalAct"
    "\<forall> a b. sufficientAct a \<longrightarrow> independent a b \<longrightarrow> superfluousAlongside b a"
  shows "superfluousAlongside naturalAct vision \<and> (sufficientAct vision \<and> independent vision naturalAct)"
  using assms by blast

lemma perpetual_beatific_activity_excludes_a_simultaneous_natural_act_only_on_an_unqualified_single_act_rule_for_its_power:
  fixes naturalAct vision :: "'kind"
    and active :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "naturalAct \<noteq> vision"
    "\<forall> t. active vision t"
    "\<forall> t a b. active a t \<longrightarrow> active b t \<longrightarrow> a = b"
  shows "\<forall> t. \<not> active naturalAct t"
  using assms by blast

lemma the_nature_perfected_in_glory_still_supplies_the_principle_of_its_own_knowledge_and_love:
  fixes angel :: "'person"
    and knowing loving :: "'kind"
    and natureRemains perfected :: "'person \<Rightarrow> bool"
    and proper retained :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "perfected angel"
    "\<forall> x. perfected x \<longrightarrow> natureRemains x"
    "proper angel knowing \<and> proper angel loving"
    "\<forall> x a. natureRemains x \<longrightarrow> proper x a \<longrightarrow> retained x a"
  shows "natureRemains angel \<and> (retained angel knowing \<and> retained angel loving)"
  using assms by blast

lemma preserving_the_natural_principle_as_a_condition_of_glory_carries_its_proper_operations_into_the_perfected_state:
  fixes angel :: "'person"
    and knowledge love :: "'kind"
    and glorious endures :: "'person \<Rightarrow> bool"
    and naturalAct retained :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "glorious angel"
    "\<forall> x. glorious x \<longrightarrow> endures x"
    "naturalAct angel knowledge \<and> naturalAct angel love"
    "\<forall> x f. naturalAct x f \<longrightarrow> endures x"
    "\<forall> x f. endures x \<longrightarrow> naturalAct x f \<longrightarrow> retained x f"
  shows "endures angel \<and> (retained angel knowledge \<and> retained angel love)"
  proof -
    have r: "\<forall>x f. naturalAct x f \<longrightarrow> retained x f" using assms(4,5) by blast
    have a: "retained angel knowledge \<and> retained angel love" using natural_acts_preserved_in_beatitude[where angel=angel and knowing=knowledge and loving=love and naturalAct=naturalAct and preservedInGlory=retained, OF assms(3) r] .
    show ?thesis using a assms(1,2) by blast
  qed

lemma the_removal_of_a_privation_is_compatible_with_the_persistence_of_the_power_that_receives_the_form:
  fixes recipient :: "'person"
    and hasForm hasPower deprived :: "'person \<Rightarrow> bool"
  assumes "hasForm recipient"
    "\<forall> x. hasForm x \<longrightarrow> hasPower x"
    "\<forall> x. deprived x \<longrightarrow> \<not> hasForm x"
  shows "(hasPower recipient \<and> \<not> deprived recipient) \<and> \<not> (\<forall> x. hasForm x \<longrightarrow> \<not> hasPower x)"
  using assms by blast

lemma a_demonstrative_ground_can_coexist_with_a_probable_ground_although_vision_removes_the_character_of_belief_in_an_unseen_object:
  fixes god :: "'person"
    and demonstration probability :: "'kind"
    and sees believesAsUnseen :: "'person \<Rightarrow> bool"
    and grounds :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and strength :: "'kind \<Rightarrow> nat"
  assumes "sees god"
    "\<forall> x. believesAsUnseen x \<longrightarrow> \<not> sees x"
    "grounds demonstration god \<and> grounds probability god"
    "strength probability < strength demonstration"
  shows "(\<not> believesAsUnseen god \<and> grounds probability god) \<and> \<not> (\<forall> x y p. strength x < strength y \<longrightarrow> grounds y p \<longrightarrow> \<not> grounds x p)"
  using vision_displaces_faith_under_the_description_of_what_is_unseen_while_two_grounds_for_the_same_conclusion_can_survive_together[where object=god and stronger=demonstration and weaker=probability and sees=sees and believesAsUnseen=believesAsUnseen and grounds=grounds and strength=strength, OF assms] assms(3) by blast

lemma the_sufficiency_of_created_beatitude_for_fulfilment_does_not_make_it_a_perfection_that_subsists_by_itself:
  fixes created divine :: "'kind"
    and sufficient inheres subsists :: "'kind \<Rightarrow> bool"
  assumes "sufficient created \<and> inheres created"
    "subsists divine"
    "\<forall> g. inheres g \<longrightarrow> \<not> subsists g"
  shows "(sufficient created \<and> \<not> subsists created) \<and> created \<noteq> divine \<and> \<not> (\<forall> g. sufficient g \<longrightarrow> subsists g)"
  using assms by metis

lemma the_restriction_on_simultaneous_acts_of_one_faculty_allows_natural_and_glorious_acts_related_by_an_order_to_one_end:
  fixes naturalAct gloriousAct :: "'kind"
    and ordered incompatible :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "ordered naturalAct gloriousAct"
    "\<forall> a b. incompatible a b \<longrightarrow> \<not> ordered a b \<and> \<not> ordered b a"
  shows "\<not> incompatible naturalAct gloriousAct \<and> \<not> (\<forall> a b. ordered a b \<longrightarrow> incompatible a b)"
  using assms by blast

end
