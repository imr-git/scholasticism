theory Aquinas_ThePlacesOfTrialAndTheContinuityOfPunishment
  imports Aquinas_TheObjectOfFearAndSorrowWithoutABodilyPassion
begin

lemma absence_of_a_bodily_alteration_from_place_rules_out_a_penal_place_only_under_a_physical_definition_of_its_effect:
  fixes demon :: "'person"
    and alters penal :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and spiritual :: "'person \<Rightarrow> bool"
  assumes "spiritual demon"
    "\<forall> d. spiritual d \<longrightarrow> (\<forall> l. \<not> alters l d)"
    "\<forall> l d. penal l d \<longrightarrow> alters l d"
  shows "\<forall> l. \<not> penal l demon"
  using assms by blast

lemma a_common_due_place_for_the_graver_fault_excludes_an_additional_assignment_only_if_the_due_place_is_exclusive:
  fixes human demon :: "'person"
    and hell air :: "'kind"
    and gravity :: "'person \<Rightarrow> nat"
    and due assigned :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "due human hell"
    "gravity human \<le> gravity demon"
    "\<forall> p q. due p hell \<longrightarrow> gravity p \<le> gravity q \<longrightarrow> due q hell"
    "\<forall> p l. due p hell \<longrightarrow> assigned p l \<longrightarrow> l = hell"
    "air \<noteq> hell"
  shows "due demon hell \<and> \<not> assigned demon air"
  using assms by blast

lemma the_absence_of_fire_from_the_air_excludes_a_penal_assignment_only_if_the_punitive_fire_must_be_present_wherever_the_spirit_is_assigned:
  fixes air :: "'kind"
    and localFire assigned :: "'kind \<Rightarrow> bool"
    and punishedByFire :: "bool"
  assumes "punishedByFire"
    "\<not> localFire air"
    "\<forall> l. assigned l \<longrightarrow> punishedByFire \<longrightarrow> localFire l"
  shows "\<not> assigned air \<and> punishedByFire"
  using assms by blast

lemma a_prison_assigned_until_judgment_imposes_an_interim_limit_without_entailing_the_proposed_change_from_celestial_to_aerial_bodies:
  fixes celestial aerial :: "'kind"
    and restrictsToAir changesBody :: "'kind \<Rightarrow> bool"
  assumes "restrictsToAir celestial \<and> changesBody celestial"
    "restrictsToAir aerial \<and> \<not> changesBody aerial"
  shows "(\<exists> r. restrictsToAir r \<and> changesBody r) \<and> \<not> (\<forall> r. restrictsToAir r \<longrightarrow> changesBody r) \<and> celestial \<noteq> aerial"
  using assms by blast

lemma a_penal_condition_and_a_providential_trial_can_assign_different_places_under_different_considerations:
  fixes spirit :: "'person"
    and now hell air :: "'kind"
    and punished tests byGuilt byTrial :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and locationForGuilt locationForTrial :: "'person \<Rightarrow> 'kind"
  assumes "punished spirit now"
    "tests spirit now"
    "\<forall> p t. punished p t \<longrightarrow> byGuilt p t"
    "\<forall> p t. tests p t \<longrightarrow> byTrial p t"
    "byGuilt spirit now \<longrightarrow> locationForGuilt spirit = hell"
    "byTrial spirit now \<longrightarrow> locationForTrial spirit = air"
    "hell \<noteq> air"
  shows "(byGuilt spirit now \<and> byTrial spirit now) \<and> locationForGuilt spirit \<noteq> locationForTrial spirit"
  proof -
  note h = punishment_and_an_interim_providential_task[where demon=spirit and interim=now and punished=punished and tests=tests and punitiveRole=byGuilt and trialRole=byTrial, OF assms(1,2,3,4)]
  show ?thesis using h assms(5,6,7) by auto
qed

lemma an_occupied_prison_before_judgment_leaves_open_whether_the_same_fallen_spirit_is_always_there:
  fixes held :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and now :: "'kind"
  assumes "\<forall> t. \<exists> p. held p t"
    "\<forall> p. \<exists> t. \<not> held p t"
  shows "(\<exists> p. held p now) \<and> \<not> (\<exists> p. \<forall> t. held p t)"
  using occupation_of_a_prison_at_every_time_need_not_fix_which_spirit_is_there[where inPrison=held, OF assms] by blast

lemma the_end_of_a_task_for_human_wayfarers_can_end_the_assignment_to_the_air_while_the_judgment_due_for_guilt_persists:
  fixes now last :: "'kind"
    and wayfarers trial penalDue :: "'kind \<Rightarrow> bool"
  assumes "trial now"
    "\<forall> t. trial t \<longrightarrow> wayfarers t"
    "\<not> wayfarers last"
    "penalDue now \<and> penalDue last"
  shows "(trial now \<and> \<not> trial last) \<and> penalDue last \<and> now \<noteq> last"
  using assms by blast

lemma a_place_apprehended_as_contrary_to_the_will_can_cause_sorrow_without_altering_the_substance_of_its_occupant:
  fixes spirit :: "'person"
    and place :: "'kind"
    and apprehends unwelcome :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and grieves changes :: "'person \<Rightarrow> bool"
    and penal :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "apprehends spirit place \<and> unwelcome spirit place"
    "\<forall> s l. apprehends s l \<longrightarrow> unwelcome s l \<longrightarrow> grieves s"
    "\<forall> s l. apprehends s l \<longrightarrow> unwelcome s l \<longrightarrow> grieves s \<longrightarrow> penal l s"
    "\<not> changes spirit"
  shows "(grieves spirit \<and> penal place spirit) \<and> \<not> (\<forall> l s. penal l s \<longrightarrow> changes s)"
  using assms by blast

lemma the_souls_same_natural_rank_does_not_supply_the_intermediate_order_on_which_the_argument_for_an_additional_assignment_depends:
  fixes soul human spirit :: "'person"
    and rank :: "'person \<Rightarrow> nat"
    and roleBySuperiority :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "rank soul = rank human"
    "rank human < rank spirit"
    "\<forall> p q. roleBySuperiority p q \<longrightarrow> rank q < rank p"
  shows "(rank human < rank spirit \<and> \<not> roleBySuperiority soul human) \<and> soul \<noteq> spirit"
  using assms less_irrefl by metis

lemma a_present_heavenly_dwelling_excludes_the_universal_postponement_of_reward_while_leaving_a_demonstration_specific_to_fallen_angels_still_to_be_supplied:
  fixes just evilSoul demon :: "'person"
    and recompensed :: "'person \<Rightarrow> bool"
    and parallel :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "recompensed just"
    "recompensed evilSoul"
    "parallel evilSoul demon"
    "\<forall> p q. parallel p q \<longrightarrow> recompensed p \<longrightarrow> recompensed q"
  shows "\<not> (\<forall> p. \<not> recompensed p) \<and> recompensed demon"
  using assms by blast

lemma a_bishops_honor_can_remain_while_he_is_away_from_his_chair_and_a_sentence_can_remain_present_to_a_spirit_away_from_its_place:
  fixes bishop spirit :: "'person"
    and chair fire :: "'kind"
    and present entitled conscious affected :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> present bishop chair \<and> \<not> present spirit fire"
    "entitled bishop chair \<and> entitled spirit fire"
    "conscious bishop chair \<and> conscious spirit fire"
    "\<forall> p l. entitled p l \<longrightarrow> conscious p l \<longrightarrow> affected p l"
  shows "(affected bishop chair \<and> affected spirit fire) \<and> \<not> (\<forall> p l. affected p l \<longrightarrow> present p l)"
  using assms by blast

lemma continuing_torment_in_two_places_does_not_settle_whether_material_fire_is_attached_to_the_traveler:
  fixes air hell :: "'kind"
    and tormented boundHere :: "'kind \<Rightarrow> bool"
  assumes "tormented air \<and> tormented hell"
    "\<not> boundHere air \<and> boundHere hell"
  shows "(tormented air \<and> \<not> boundHere air) \<and> (tormented hell \<and> boundHere hell) \<and> \<not> (\<forall> l. tormented l \<longrightarrow> boundHere l)"
  using assms by blast

lemma a_request_to_remain_in_the_region_for_the_sake_of_doing_harm_does_not_imply_relief_from_the_penalty_already_carried_there:
  fixes region abyss :: "'kind"
    and penalty opportunity :: "'kind \<Rightarrow> nat"
    and prefers :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "penalty region = penalty abyss"
    "opportunity abyss < opportunity region"
    "\<forall> l k. opportunity k < opportunity l \<longrightarrow> prefers l k"
  shows "prefers region abyss \<and> \<not> (penalty region < penalty abyss) \<and> region \<noteq> abyss"
  using assms by auto

end
