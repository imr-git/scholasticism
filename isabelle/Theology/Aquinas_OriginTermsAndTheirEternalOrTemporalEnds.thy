theory Aquinas_OriginTermsAndTheirEternalOrTemporalEnds
  imports Aquinas_OriginAndANewModeOfPresence
begin

lemma identifying_the_time_of_sending_with_the_time_of_paternal_generation_would_make_mission_eternal:
  fixes born sent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. born t"
    "\<forall> t. born t \<longrightarrow> sent t"
  shows "(\<forall> t. sent t) \<and> \<not> (\<exists> t. \<not> sent t)"
  using assms by blast

lemma the_rule_requiring_intrinsic_change_for_every_new_predicate_would_exclude_temporal_sending:
  fixes state :: "'kind \<Rightarrow> 'kind"
    and sent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> s t. \<not> sent s \<longrightarrow> sent t \<longrightarrow> state s \<noteq> state t"
    "\<forall> s t. state s = state t"
  shows "\<not> (\<exists> s t. \<not> sent s \<and> sent t)"
  using assms by blast

lemma an_eternal_procession_yields_an_eternal_mission_only_if_what_mission_adds_is_already_included:
  fixes before :: "'kind"
    and proceeds mission recipient :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. proceeds t"
    "\<not> recipient before"
    "\<forall> t. mission t \<longrightarrow> recipient t"
    "\<forall> t. mission t \<longrightarrow> proceeds t"
  shows "(\<forall> t. mission t \<longrightarrow> proceeds t) \<and> \<not> (\<forall> t. proceeds t \<longrightarrow> mission t)"
  using assms by blast

lemma pauls_sending_at_the_fullness_of_time_has_a_temporal_terminus_in_the_birth_from_a_woman:
  fixes before fullness :: "'kind"
    and sonExists birthFromWoman sent :: "'kind \<Rightarrow> bool"
  assumes "birthFromWoman fullness \<and> sent fullness"
    "sonExists before \<and> \<not> birthFromWoman before"
    "\<forall> t. sent t \<longrightarrow> birthFromWoman t"
  shows "(sonExists before \<and> \<not> sent before) \<and> sent fullness \<and> before \<noteq> fullness"
  using assms by metis

lemma specifying_the_terminus_separates_generation_and_spiration_from_mission_and_giving:
  fixes divineBirth visible invisible :: "'kind"
    and process hasEternalEnd hasTemporalEnd mission :: "'kind \<Rightarrow> bool"
  assumes "process divineBirth \<and> process visible \<and> process invisible"
    "hasEternalEnd divineBirth \<and> hasTemporalEnd visible \<and> hasTemporalEnd invisible"
    "\<forall> t. hasEternalEnd t \<longrightarrow> \<not> hasTemporalEnd t"
    "\<forall> t. mission t \<longleftrightarrow> process t \<and> hasTemporalEnd t"
  shows "(\<not> mission divineBirth \<and> mission visible \<and> mission invisible) \<and> \<not> (\<forall> t. process t \<longrightarrow> hasEternalEnd t)"
  using assms by blast

lemma the_eternal_personal_gift_can_precede_every_giving_to_an_actual_recipient:
  fixes early :: "'kind"
    and proceeds gift :: "'kind \<Rightarrow> bool"
    and given existsAt :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> t. proceeds t"
    "\<forall> t. proceeds t \<longrightarrow> gift t"
    "\<forall> p. \<not> existsAt early p"
    "\<forall> t p. given t p \<longrightarrow> existsAt t p"
  shows "(\<forall> t. gift t) \<and> \<not> (\<forall> t. gift t \<longrightarrow> (\<exists> p. given t p))"
  using eternal_procession_grounds_the_name_gift_before_any_temporal_act_of_giving_to_a_creature[where early=early and proceeds=proceeds and gift=gift and given=given and existsAt=existsAt, OF assms(1,2,3,4)] by blast

lemma the_temporal_birth_and_the_eternal_ground_of_being_sendable_answer_different_questions:
  fixes before fullness :: "'kind"
    and fromFather sendable bornFromMary visiblySent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. fromFather t"
    "\<forall> t. fromFather t \<longrightarrow> sendable t"
    "\<forall> t. visiblySent t \<longleftrightarrow> bornFromMary t"
    "\<not> bornFromMary before \<and> bornFromMary fullness"
  shows "(sendable before \<and> \<not> visiblySent before) \<and> (sendable fullness \<and> visiblySent fullness) \<and> \<not> (\<forall> t. sendable t \<longrightarrow> visiblySent t)"
  using assms by blast

lemma gregorys_unincarnate_spirit_excludes_restricting_all_mission_to_incarnation:
  fixes son spirit :: "'person"
    and comesFrom sent incarnate :: "'person \<Rightarrow> bool"
  assumes "comesFrom son \<and> comesFrom spirit"
    "sent son \<and> sent spirit"
    "incarnate son"
    "\<not> incarnate spirit"
  shows "(\<exists> p. comesFrom p \<and> sent p \<and> incarnate p) \<and> (\<exists> p. comesFrom p \<and> sent p \<and> \<not> incarnate p) \<and> \<not> (\<forall> p. sent p \<longrightarrow> incarnate p)"
  using assms by blast

lemma a_new_reception_can_change_whom_the_mission_is_said_to_reach_while_the_divine_state_is_fixed:
  fixes early late :: "'kind"
    and possesses saidToReceiveMission :: "'kind \<Rightarrow> bool"
    and divineState :: "'kind \<Rightarrow> 'kind"
  assumes "\<not> possesses early"
    "possesses late"
    "\<forall> t. saidToReceiveMission t \<longleftrightarrow> possesses t"
    "divineState early = divineState late"
  shows "(\<not> saidToReceiveMission early \<and> saidToReceiveMission late \<and> divineState early = divineState late) \<and> early \<noteq> late"
  using the_animal_changes_the_columns_right_hand_designation_without_a_change_in_the_column[where earlier=early and later=late and subjectExists=possesses and titleApplies=saidToReceiveMission and divineState=divineState, OF assms(1,2,3,4)] .

lemma diverse_termini_of_procession_do_not_double_the_personal_source:
  fixes eternal temporal :: "'kind"
    and oneSource :: "'person"
    and startsFrom :: "'kind \<Rightarrow> 'person"
    and endOf :: "'kind \<Rightarrow> 'kind"
  assumes "startsFrom eternal = oneSource \<and> startsFrom temporal = oneSource"
    "endOf eternal \<noteq> endOf temporal"
  shows "(startsFrom eternal = startsFrom temporal \<and> eternal \<noteq> temporal) \<and> \<not> (\<forall> x y. endOf x \<noteq> endOf y \<longrightarrow> startsFrom x \<noteq> startsFrom y)"
  using assms by metis

end
