theory The_Watchmans_Obligation_And_The_Referents_Of_A_Prophetic_Judgment
  imports Lombard_Signs_And_Permission_Arguments Aquinas_WorldlyAdherenceAndNamesAppliedToCreatedThings Lombard_Decalogue_And_Veracity_Arguments Whose_Good_Follows_From_The_Withdrawal
begin

lemma the_snare_of_the_foolish_in_wisdom_can_arise_when_a_real_created_material_is_appointed_for_worship:
  fixes idol :: "'c"
    and hasForm made setForWorship disorder snare intendedAsSnare :: "'c \<Rightarrow> bool"
  assumes "hasForm idol"
    "\<forall> x. hasForm x \<longrightarrow> made x"
    "setForWorship idol"
    "\<forall> x. setForWorship x \<longrightarrow> disorder x"
    "\<forall> x. setForWorship x \<longrightarrow> snare x"
    "\<forall> x. made x \<longrightarrow> \<not> intendedAsSnare x"
  shows "(made idol \<and> disorder idol \<and> snare idol \<and> \<not> intendedAsSnare idol) \<and> \<not> (\<forall> x. snare x \<longrightarrow> intendedAsSnare x)"
proof -
  note h = a_real_artifact_can_come_from_created_matter_while_its_idolatrous_use_is_disordered[where idol=idol and hasForm=hasForm and made=made and setForWorship=setForWorship and disorder=disorder, OF assms(1-4)]
  from h assms(3,5,6) show ?thesis by blast
qed

lemma the_same_failure_of_a_hearer_to_turn_can_leave_a_silent_sentinel_liable_and_a_faithful_sentinel_clear:
  fixes silent faithful :: "'e"
    and commissioned warns persists dies liable :: "'e \<Rightarrow> bool"
  assumes "commissioned silent \<and> commissioned faithful"
    "\<not> warns silent \<and> warns faithful"
    "persists silent \<and> persists faithful"
    "\<forall> e. persists e \<longrightarrow> dies e"
    "\<forall> e. commissioned e \<longrightarrow> (liable e \<longleftrightarrow> \<not> warns e)"
  shows "(dies silent \<and> liable silent) \<and> (dies faithful \<and> \<not> liable faithful) \<and> silent \<noteq> faithful \<and> \<not> (\<forall> e. dies e \<longrightarrow> liable e)"
  using assms by blast

lemma not_adding_a_gift_and_withdrawing_a_gift_previously_present_have_different_histories_under_the_pauline_gloss:
  fixes neverGiven withdrawn :: "'e"
    and earlier later omitted reclaimed :: "'e \<Rightarrow> bool"
  assumes "omitted neverGiven \<and> reclaimed withdrawn"
    "\<forall> e. omitted e \<longrightarrow> \<not> earlier e \<and> \<not> later e"
    "\<forall> e. reclaimed e \<longrightarrow> earlier e \<and> \<not> later e"
  shows "(\<not> earlier neverGiven \<and> \<not> later neverGiven) \<and> (earlier withdrawn \<and> \<not> later withdrawn) \<and> neverGiven \<noteq> withdrawn \<and> \<not> (\<forall> e. \<not> later e \<longrightarrow> earlier e)"
  using assms by blast

lemma the_avaricious_person_who_rebukes_his_condition_can_refrain_from_robbery_while_the_condition_remains:
  fixes idle walking :: "'e"
    and hasAvarice rebukes servesGreed takes defectiveFoot steps limps :: "'e \<Rightarrow> bool"
  assumes "hasAvarice idle \<and> rebukes idle \<and> \<not> servesGreed idle"
    "\<forall> e. takes e \<longrightarrow> servesGreed e"
    "defectiveFoot idle \<and> \<not> steps idle"
    "defectiveFoot walking \<and> steps walking"
    "\<forall> e. limps e \<longleftrightarrow> defectiveFoot e \<and> steps e"
  shows "(hasAvarice idle \<and> rebukes idle \<and> \<not> takes idle) \<and> (defectiveFoot idle \<and> \<not> limps idle) \<and> limps walking \<and> \<not> (\<forall> e. hasAvarice e \<longrightarrow> takes e)"
  using assms by blast

lemma the_dependence_of_an_act_as_being_and_as_actual_exercise_can_converge_on_one_step_while_its_defect_has_a_different_source:
  fixes step :: "'e"
    and first mover :: "'a"
    and existsAsBeing exercise :: "'e \<Rightarrow> bool"
    and agentOf dependsForAct deficientIn sourceOfBeing sourceOfExercise sourceOfDefect :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "existsAsBeing step \<and> exercise step"
    "\<forall> e. existsAsBeing e \<longrightarrow> sourceOfBeing first e"
    "agentOf mover step"
    "\<forall> a e. agentOf a e \<longrightarrow> exercise e \<longrightarrow> dependsForAct a e"
    "\<forall> a e. dependsForAct a e \<longrightarrow> sourceOfExercise first e"
    "deficientIn mover step"
    "\<forall> a e. sourceOfDefect a e \<longleftrightarrow> deficientIn a e"
    "\<not> deficientIn first step"
  shows "(sourceOfBeing first step \<and> sourceOfExercise first step) \<and> (sourceOfDefect mover step \<and> \<not> sourceOfDefect first step) \<and> first \<noteq> mover"
  using assms by blast

lemma the_three_referents_of_the_title_in_second_corinthians_leave_only_one_creator_and_distinguish_judgment_suggestion_and_attachment:
  fixes god tempter appetite :: "'p"
    and adherent :: "'k"
    and worldly :: "'k \<Rightarrow> bool"
    and follows :: "'k \<Rightarrow> 'p \<Rightarrow> bool"
    and calledGod madeWorld trueGod judges suggests obstructs :: "'p \<Rightarrow> bool"
  assumes "tempter \<noteq> god \<and> appetite \<noteq> god"
    "worldly adherent \<and> follows adherent tempter"
    "\<forall> a p. worldly p \<longrightarrow> follows p a \<longrightarrow> calledGod a"
    "madeWorld god"
    "\<forall> a. madeWorld a \<longrightarrow> a = god"
    "\<forall> a. trueGod a \<longrightarrow> madeWorld a"
    "calledGod appetite"
    "judges god \<and> suggests tempter \<and> obstructs appetite"
  shows "(madeWorld god \<and> judges god) \<and> (calledGod tempter \<and> suggests tempter \<and> \<not> madeWorld tempter) \<and> (calledGod appetite \<and> obstructs appetite \<and> \<not> madeWorld appetite) \<and> \<not> (\<forall> x. calledGod x \<longrightarrow> trueGod x)"
proof -
  note h = a_worldly_adherents_title_for_the_tempter_and_pauls_parallel_about_the_belly_have_no_power_to_make_either_a_creator[where god=god and tempter=tempter and belly=appetite and adherent=adherent and worldly=worldly and follows=follows and calledGod=calledGod and madeWorld=madeWorld and trueGod=trueGod, OF assms(1-7)]
  from h assms(4,8) show ?thesis by blast
qed

lemma the_conversion_of_some_hearers_after_the_resurrection_does_not_require_that_the_same_hearers_had_believed_at_the_time_of_the_parables:
  fixes penitent other :: "'p"
    and parables later :: "'t"
    and grasp believes converted :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and closed :: "'p \<Rightarrow> bool"
  assumes "\<not> grasp penitent parables"
    "\<forall> p t. believes p t \<longrightarrow> grasp p t"
    "converted penitent later"
    "\<forall> p t. converted p t \<longrightarrow> believes p t"
    "closed penitent \<and> closed other"
    "\<not> converted other later"
  shows "(\<not> believes penitent parables \<and> believes penitent later \<and> parables \<noteq> later) \<and> (closed penitent \<and> converted penitent later) \<and> \<not> (\<forall> p. closed p \<longrightarrow> converted p later)"
  using assms by blast

lemma grasping_what_is_said_before_assent_and_understanding_what_is_ineffable_after_faith_impose_no_circular_requirement:
  fixes hearer :: "'p"
    and understandsWords believes understandsEnd :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. believes p \<longrightarrow> understandsWords p"
    "\<forall> p. understandsEnd p \<longrightarrow> believes p"
    "understandsWords hearer \<and> \<not> believes hearer"
  shows "(\<forall> p. understandsEnd p \<longrightarrow> understandsWords p) \<and> (understandsWords hearer \<and> \<not> understandsEnd hearer) \<and> \<not> (\<forall> p. understandsWords p \<longrightarrow> understandsEnd p)"
  using assms by blast

lemma the_benefit_received_by_a_martyr_gives_neither_moral_goodness_to_the_persecutors_deed_nor_a_benefit_to_every_person_involved:
  fixes wrong :: "'a"
    and fruit :: "'b"
    and martyr tyrant :: "'p"
    and occasions :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and goodFruit :: "'b \<Rightarrow> bool"
    and goodInItself :: "'a \<Rightarrow> bool"
    and receives :: "'p \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "occasions wrong fruit"
    "goodFruit fruit"
    "\<not> goodInItself wrong"
    "receives martyr fruit \<and> \<not> receives tyrant fruit"
  shows "((\<exists> b. occasions wrong b \<and> goodFruit b) \<and> \<not> goodInItself wrong) \<and> (receives martyr fruit \<and> martyr \<noteq> tyrant) \<and> \<not> (\<forall> p. receives p fruit)"
proof -
  note h = a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself[where fault=wrong and fruit=fruit and occasions=occasions and goodFruit=goodFruit and goodInItself=goodInItself, OF assms(1-3)]
  from h assms(4) show ?thesis by blast
qed

lemma inseparability_of_a_defect_in_every_instance_of_an_act_does_not_transfer_every_cause_of_its_positive_character_to_its_defect:
  fixes first creature :: "'c"
    and motion flaw :: "'k"
    and actual :: "'e"
    and explains :: "'c \<Rightarrow> 'k \<Rightarrow> bool"
    and existsAsAct goodAsBeing orderly culpable :: "'k \<Rightarrow> bool"
    and present :: "'e \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "explains first motion"
    "explains creature flaw \<and> \<not> explains first flaw"
    "existsAsAct motion"
    "\<forall> a. existsAsAct a \<longrightarrow> goodAsBeing a"
    "culpable motion"
    "\<forall> a. culpable a \<longrightarrow> \<not> orderly a"
    "present actual motion"
    "\<forall> e. present e motion \<longrightarrow> present e flaw"
  shows "(present actual motion \<and> present actual flaw \<and> motion \<noteq> flaw) \<and> (explains first motion \<and> \<not> explains first flaw) \<and> \<not> (\<forall> k j. (\<forall> e. present e k \<longrightarrow> present e j) \<longrightarrow> explains first k \<longrightarrow> explains first j)"
proof -
  note h = one_limping_step_can_derive_its_movement_from_a_power_without_its_unevenness_deriving_from_that_power[where first=first and creature=creature and motion=motion and flaw=flaw and explains=explains and existsAsAct=existsAsAct and goodAsBeing=goodAsBeing and orderly=orderly and culpable=culpable, OF assms(1-6)]
  from h assms(7,8) show ?thesis by blast
qed

lemma a_prophet_asking_for_a_judgment_and_a_prophet_commanded_to_proclaim_it_can_both_speak_without_producing_the_resistance_described:
  fixes petition commission :: "'r"
    and asks announces producesResistance wordOfJudgment :: "'r \<Rightarrow> bool"
  assumes "asks petition \<and> \<not> announces petition"
    "announces commission"
    "\<forall> r. asks r \<longrightarrow> wordOfJudgment r \<and> \<not> producesResistance r"
    "\<forall> r. announces r \<longrightarrow> wordOfJudgment r \<and> \<not> producesResistance r"
  shows "(wordOfJudgment petition \<and> wordOfJudgment commission \<and> petition \<noteq> commission) \<and> (\<not> producesResistance petition \<and> \<not> producesResistance commission) \<and> \<not> (\<forall> r. wordOfJudgment r \<longrightarrow> producesResistance r)"
  using assms by blast

end
