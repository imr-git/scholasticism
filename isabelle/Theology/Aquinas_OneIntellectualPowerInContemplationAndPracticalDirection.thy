theory Aquinas_OneIntellectualPowerInContemplationAndPracticalDirection
  imports Aquinas_IntelligenceAsAnActAndTheSeveralNamesOfTheIntellect
begin

lemma the_inference_from_motion_to_a_separate_faculty_needs_practical_direction_to_count_as_executing_the_motion:
  fixes mind :: "'person"
    and action :: "'kind"
    and directs executes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and apprehends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "apprehends mind action"
    "directs mind action"
    "\<not> executes mind action"
  shows "(apprehends mind action \<and> directs mind action \<and> \<not> executes mind action) \<and> \<not> (\<forall> p k. directs p k \<longrightarrow> executes p k)"
  using assms by blast

lemma knowing_and_desiring_a_single_good_can_differ_in_formal_aspect_without_giving_practical_and_speculative_thought_different_formal_objects:
  fixes knowledge desire :: "'person"
    and fruit :: "'kind"
    and material aspect :: "'person \<Rightarrow> 'kind"
  assumes "material knowledge = fruit \<and> material desire = fruit"
    "aspect knowledge \<noteq> aspect desire"
  shows "(material knowledge = material desire \<and> knowledge \<noteq> desire) \<and> \<not> (\<forall> x y. material x = material y \<longrightarrow> aspect x = aspect y)"
  by (rule knowing_a_thing_and_desiring_it_can_share_their_material_object_with_different_formal_aspects[where knowledge=knowledge and desire=desire and fruit=fruit and material=material and aspect=aspect, OF assms])

lemma the_distinct_sensory_offices_of_imagination_and_estimation_would_imply_two_intellectual_powers_only_if_the_correspondence_preserved_every_distinction:
  fixes picture estimate contemplate act :: "'person"
    and power :: "'person \<Rightarrow> 'kind"
  assumes "power picture \<noteq> power estimate"
    "power contemplate = power act"
  shows "(picture \<noteq> estimate \<and> power contemplate = power act) \<and> \<not> (power picture \<noteq> power estimate \<longrightarrow> power contemplate \<noteq> power act)"
  using assms by metis

lemma extending_the_end_of_an_intellectual_judgment_to_action_can_leave_its_power_and_its_known_truth_in_place:
  fixes contemplating directing :: "'person"
    and content power :: "'person \<Rightarrow> 'kind"
    and forAction :: "'person \<Rightarrow> bool"
  assumes "content contemplating = content directing \<and> power contemplating = power directing"
    "\<not> forAction contemplating \<and> forAction directing"
  shows "(contemplating \<noteq> directing \<and> content contemplating = content directing \<and> power contemplating = power directing) \<and> \<not> (\<forall> x y. power x = power y \<longrightarrow> (forAction x \<longleftrightarrow> forAction y))"
  using assms by metis

lemma aristotles_case_of_incontinence_separates_the_intellectual_direction_to_avoid_something_from_its_actual_avoidance:
  fixes chooser :: "'person"
    and course :: "'kind"
    and judgesAvoid followsDesire avoids :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "judgesAvoid chooser course"
    "followsDesire chooser course"
    "\<forall> p k. followsDesire p k \<longrightarrow> \<not> avoids p k"
  shows "(judgesAvoid chooser course \<and> \<not> avoids chooser course) \<and> \<not> (\<forall> p k. judgesAvoid p k \<longrightarrow> avoids p k)"
  using assms by blast

lemma differences_of_size_or_of_the_kind_of_thing_seen_do_not_split_the_power_of_seeing_color:
  fixes large small :: "'person"
    and visible size faculty :: "'person \<Rightarrow> 'kind"
  assumes "visible large = visible small"
    "size large \<noteq> size small"
    "\<forall> x y. visible x = visible y \<longrightarrow> faculty x = faculty y"
  shows "(faculty large = faculty small \<and> size large \<noteq> size small) \<and> \<not> (\<forall> x y. size x \<noteq> size y \<longrightarrow> faculty x \<noteq> faculty y)"
  by (rule different_sizes_and_acquired_skills_of_colored_subjects_need_not_specify_different_acts_of_sight[where musician=large and grammarian=small and visibleKind=visible and skill=size and sightOf=faculty, OF assms])

lemma ordering_a_known_truth_to_work_changes_the_end_of_the_act_without_changing_the_intellectual_power_that_knows_it:
  fixes practical speculative :: "'person"
    and truth :: "'kind"
    and objectOf :: "'person \<Rightarrow> 'kind"
    and facultyFor :: "'kind \<Rightarrow> 'person"
    and exercised :: "'person \<Rightarrow> 'person"
    and forAction :: "'person \<Rightarrow> bool"
  assumes "objectOf practical = truth"
    "objectOf speculative = truth"
    "\<forall> a. exercised a = facultyFor (objectOf a)"
    "forAction practical \<and> \<not> forAction speculative"
  shows "(exercised practical = exercised speculative \<and> practical \<noteq> speculative) \<and> (forAction practical \<and> \<not> forAction speculative)"
  proof -
  note h = practical_and_speculative_thought_share_a_formal_object[where practical=practical and speculative=speculative and truth=truth and objectOf=objectOf and facultyFor=facultyFor and exercisedPower=exercised, OF assms(1-3)]
  show ?thesis using h assms by metis
qed

lemma an_intellect_can_direct_the_same_motion_executed_by_another_principle:
  fixes intellect executor :: "'person"
    and task :: "'kind"
    and directs performs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "directs intellect task"
    "performs executor task"
    "\<not> performs intellect task"
  shows "(directs intellect task \<and> performs executor task \<and> intellect \<noteq> executor) \<and> \<not> (\<forall> a k. directs a k \<longrightarrow> performs a k)"
  using assms by metis

lemma the_truth_someone_desires_to_know_and_the_good_someone_recognizes_as_to_be_done_fall_under_distinct_relations:
  fixes learner chooser :: "'person"
    and truth goodCourse :: "'kind"
    and desirable intelligible :: "'kind \<Rightarrow> bool"
    and desires knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and forWork :: "'kind \<Rightarrow> bool"
  assumes "desirable truth"
    "\<forall> k. desirable k \<longrightarrow> desires learner k"
    "intelligible goodCourse \<and> forWork goodCourse"
    "\<forall> k. intelligible k \<longrightarrow> forWork k \<longrightarrow> knows chooser k"
  shows "(desires learner truth \<and> desirable truth) \<and> (knows chooser goodCourse \<and> forWork goodCourse)"
  using assms by blast

lemma converging_on_intelligible_truth_can_unify_intellectual_acts_whose_sensory_antecedents_require_different_powers:
  fixes appearance danger :: "'person"
    and sensory intellectual :: "'person \<Rightarrow> 'kind"
  assumes "sensory appearance \<noteq> sensory danger"
    "intellectual appearance = intellectual danger"
  shows "(appearance \<noteq> danger \<and> intellectual appearance = intellectual danger) \<and> \<not> (\<forall> x y. sensory x \<noteq> sensory y \<longrightarrow> intellectual x \<noteq> intellectual y)"
  using assms by metis

end
