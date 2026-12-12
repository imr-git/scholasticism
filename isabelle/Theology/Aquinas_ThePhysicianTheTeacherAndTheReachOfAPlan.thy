theory Aquinas_ThePhysicianTheTeacherAndTheReachOfAPlan
  imports Aquinas_TheOxTheContingentOutcomeAndUniversalCare
begin

lemma two_dependent_offices_for_mortal_things_and_human_actions_can_be_distinguished_from_the_extent_of_the_first_plan:
  fixes universal individual action :: "'subject"
    and first heavenly daemon :: "'office"
    and entrusted :: "'office \<Rightarrow> 'subject \<Rightarrow> bool"
    and appointed :: "'office \<Rightarrow> 'office \<Rightarrow> bool"
    and known :: "'subject \<Rightarrow> bool"
  assumes "entrusted first universal \<and> entrusted heavenly individual \<and> entrusted daemon action"
    "appointed heavenly first \<and> appointed daemon first"
    "\<forall> s. known s"
  shows "(\<exists> p. appointed p first \<and> entrusted p individual) \<and> (\<exists> p. appointed p first \<and> entrusted p action) \<and> (known individual \<and> known action)"
  using dependence_of_the_two_lower_providences_on_the_first_does_not_identify_their_distinct_assignments[where universal=universal and individual=individual and action=action and first=first and heavenly=heavenly and daemon=daemon and entrusted=entrusted and appointedBy=appointed, OF assms(1,2)] assms(3) by blast

lemma the_preference_for_one_sufficient_agent_applies_only_if_it_can_produce_every_effect_being_compared:
  fixes teachingPower :: "'benefit"
    and alone throughOthers :: "'benefit \<Rightarrow> bool"
  assumes "throughOthers teachingPower"
    "\<not> alone teachingPower"
  shows "\<not> (\<forall> g. throughOthers g \<longrightarrow> alone g) \<and> (\<exists> g. throughOthers g \<and> \<not> alone g)"
  using assms by blast

lemma a_king_who_cannot_be_at_every_place_needs_local_administrators_only_given_the_need_for_someone_present_to_act:
  fixes distant :: "'place"
    and kingActs ministerActs present :: "'place \<Rightarrow> bool"
  assumes "\<not> present distant"
    "\<forall> p. kingActs p \<longrightarrow> present p"
    "kingActs distant \<or> ministerActs distant"
  shows "ministerActs distant \<and> \<not> kingActs distant"
  using assms by blast

lemma augustines_sequence_from_lower_bodies_through_higher_agents_to_god_requires_transitivity_for_its_ultimate_reach:
  fixes low subtle rational sinful justRuler god :: "'being"
    and under :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "under low subtle \<and> under subtle rational \<and> under sinful justRuler \<and> under justRuler god"
    "rational = justRuler \<or> under rational justRuler"
    "\<forall> x y z. under x y \<longrightarrow> under y z \<longrightarrow> under x z"
  shows "under low god \<and> under sinful god"
  using assms by metis

lemma a_practical_plan_confined_to_universals_misses_a_particular_required_for_the_best_physicians_treatment:
  fixes detail :: "'detail"
    and doctor divine :: "'agent"
    and relevant general :: "'detail \<Rightarrow> bool"
    and knows :: "'agent \<Rightarrow> 'detail \<Rightarrow> bool"
    and best :: "'agent \<Rightarrow> bool"
  assumes "relevant detail \<and> \<not> knows doctor detail"
    "\<forall> d. general d \<longrightarrow> knows doctor d"
    "\<forall> a d. best a \<longrightarrow> relevant d \<longrightarrow> knows a d"
    "best divine"
  shows "(\<not> best doctor \<and> (\<forall> d. general d \<longrightarrow> knows doctor d)) \<and> (\<forall> d. relevant d \<longrightarrow> knows divine d)"
  using assms by blast

lemma teaching_a_pupil_to_teach_communicates_a_second_perfection_inside_the_original_teachers_plan:
  fixes pupil neighbor :: "'person"
    and planned instructed canTeach :: "'person \<Rightarrow> bool"
    and guides :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p. planned p"
    "instructed pupil"
    "\<forall> p. instructed p \<longrightarrow> canTeach p"
    "\<forall> p. canTeach p \<longrightarrow> guides p neighbor"
    "pupil \<noteq> neighbor"
  shows "(planned neighbor \<and> guides pupil neighbor) \<and> (\<exists> x. x \<noteq> pupil \<and> guides pupil x) \<and> instructed pupil"
  using immediate_providence_and_delegated_execution_are_compatible[where pupil=pupil and neighbor=neighbor and directlyPlanned=planned and instructed=instructed and teacherFor=canTeach and guides=guides, OF assms(1,2,3,4)] assms(2,5) by metis

lemma the_exclusion_of_particulars_from_the_first_plan_is_incompatible_with_immediate_design_even_if_their_execution_is_delegated:
  fixes task :: "'work"
    and assigned foreseen executed :: "'work \<Rightarrow> bool"
  assumes "foreseen task"
    "assigned task"
    "\<forall> w. assigned w \<longrightarrow> executed w"
  shows "(foreseen task \<and> executed task) \<and> \<not> (\<forall> w. executed w \<longrightarrow> \<not> foreseen w)"
  using a_ruler_who_plans_the_work_executed_by_a_minister_has_no_defect_of_ignorance_on_that_account[where work=task and assigned=assigned and knowsInDetail=foreseen and doneByMinister=executed, OF assms] assms by blast

lemma doing_everything_without_a_secondary_cause_would_remove_the_created_perfection_of_causing_even_if_the_same_beneficiary_were_helped:
  fixes effect planned :: "'work \<Rightarrow> bool"
    and empowered achieves :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
  assumes "\<forall> x. effect x \<longrightarrow> planned x"
    "\<exists> c x. effect x \<and> empowered c x"
    "\<forall> c x. empowered c x \<longrightarrow> achieves c x"
  shows "(\<exists> x c. planned x \<and> empowered c x \<and> achieves c x) \<and> \<not> (\<forall> x c. planned x \<longrightarrow> \<not> achieves c x)"
  using the_created_agents_capacity_for_a_particular_work_can_be_planned_in_the_very_order_it_executes[where isEffect=effect and inPlan=planned and granted=empowered and achieves=achieves, OF assms] .

lemma a_ruler_can_display_royal_power_in_an_ordered_ministry_without_needing_the_minister_to_make_good_an_absence:
  fixes service :: "'task"
    and present sufficient orderedMinistry manifests :: "'task \<Rightarrow> bool"
  assumes "present service \<and> sufficient service"
    "orderedMinistry service"
    "\<forall> t. orderedMinistry t \<longrightarrow> manifests t"
  shows "(orderedMinistry service \<and> manifests service) \<and> \<not> (\<forall> t. orderedMinistry t \<longrightarrow> \<not> present t \<or> \<not> sufficient t)"
  using assms by blast

end
