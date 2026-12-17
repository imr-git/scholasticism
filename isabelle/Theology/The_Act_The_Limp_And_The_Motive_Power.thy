theory The_Act_The_Limp_And_The_Motive_Power
  imports The_Watchman_And_The_Origin_Of_Disorder
begin

lemma the_denial_that_a_sinful_act_is_a_thing_yields_an_exclusion_from_divine_causality_only_with_the_same_sense_of_thing:
  fixes act :: "'k"
    and thing caused :: "'k \<Rightarrow> bool"
  assumes "\<not> thing act"
    "\<forall> x. caused x \<longrightarrow> thing x"
  shows "\<not> caused act"
  using assms by blast

lemma a_limp_can_be_an_actual_movement_while_the_damaged_foot_and_its_defect_can_remain_when_the_movement_ceases:
  fixes moving resting :: "'t"
    and footPresent damaged walking limping :: "'t \<Rightarrow> bool"
  assumes "(footPresent moving \<and> damaged moving \<and> walking moving) \<and> (footPresent resting \<and> damaged resting \<and> \<not> walking resting)"
    "\<forall> t. limping t \<longleftrightarrow> walking t \<and> damaged t"
  shows "(limping moving \<and> \<not> limping resting) \<and> (footPresent resting \<and> damaged resting) \<and> \<not> (\<forall> t. damaged t \<longrightarrow> limping t)"
  using assms by blast

lemma the_human_case_would_exclude_divine_causation_of_the_act_if_causation_of_the_act_were_sufficient_for_authorship_of_its_fault:
  fixes god human :: "'c"
    and causesAct causesFault :: "'c \<Rightarrow> bool"
  assumes "causesAct human \<and> causesFault human"
    "\<not> causesFault god"
    "(causesAct human \<and> causesFault human) \<longrightarrow> (\<forall> c. causesAct c \<longrightarrow> causesFault c)"
  shows "\<not> causesAct god"
  using assms by blast

lemma the_creator_and_the_created_agent_can_both_stand_in_a_causal_relation_to_the_act_while_only_one_fails_to_follow_the_due_order:
  fixes god human :: "'c"
    and causesAct failsRule causesFault principallyIntendsDefect :: "'c \<Rightarrow> bool"
  assumes "causesAct god \<and> causesAct human"
    "\<not> failsRule god \<and> failsRule human"
    "\<forall> c. causesFault c \<longleftrightarrow> causesAct c \<and> failsRule c"
    "\<not> principallyIntendsDefect human"
  shows "(causesFault human \<and> \<not> causesFault god) \<and> (\<not> principallyIntendsDefect human \<and> \<not> (\<forall> c. causesAct c \<longrightarrow> causesFault c))"
  using assms by blast

lemma the_objector_moves_from_a_bad_species_of_act_to_divine_authorship_of_its_fault_by_treating_the_defect_as_the_specific_difference:
  fixes act :: "'a"
    and badBySpecies causesAct causesDefect :: "'a \<Rightarrow> bool"
  assumes "badBySpecies act"
    "\<forall> a. causesAct a \<longrightarrow> badBySpecies a \<longrightarrow> causesDefect a"
    "\<not> causesDefect act"
  shows "\<not> causesAct act"
  using assms by blast

lemma a_shared_privation_does_not_determine_a_single_species_when_the_acts_differ_in_their_specifying_objects:
  fixes x y :: "'a"
    and obj :: "'a \<Rightarrow> 'o"
    and species :: "'a \<Rightarrow> 's"
    and privation :: "'a \<Rightarrow> bool"
  assumes "privation x \<and> privation y"
    "obj x \<noteq> obj y"
    "\<forall> a b. species a = species b \<longrightarrow> obj a = obj b"
  shows "(privation x \<and> privation y \<and> species x \<noteq> species y) \<and> \<not> (\<forall> a b. privation a \<longrightarrow> privation b \<longrightarrow> species a = species b)"
proof -
 note diff = the_chosen_object_distinguishes_sins_in_species[where objectOf=obj and species=species and x=x and y=y, OF assms(2,3)]
 from diff assms(1) show ?thesis by blast
qed

lemma the_application_of_augustines_account_of_motion_to_a_free_act_requires_the_scope_of_the_causal_claim_to_extend_to_voluntary_motion:
  fixes choice :: "'m"
    and bodily freeMotion motion fromDivineWill :: "'m \<Rightarrow> bool"
  assumes "freeMotion choice"
    "\<forall> x. freeMotion x \<longrightarrow> motion x"
    "\<forall> x. bodily x \<longrightarrow> fromDivineWill x"
    "(\<forall> x. bodily x \<longrightarrow> fromDivineWill x) \<longrightarrow> (\<forall> x. motion x \<longrightarrow> fromDivineWill x)"
  shows "freeMotion choice \<and> fromDivineWill choice"
  using assms by blast

lemma one_limping_step_can_derive_its_movement_from_a_power_without_its_unevenness_deriving_from_that_power:
  fixes first creature :: "'c"
    and motion flaw :: "'k"
    and explains :: "'c \<Rightarrow> 'k \<Rightarrow> bool"
    and existsAsAct goodAsBeing orderly culpable :: "'k \<Rightarrow> bool"
  assumes "explains first motion"
    "explains creature flaw \<and> \<not> explains first flaw"
    "existsAsAct motion"
    "\<forall> a. existsAsAct a \<longrightarrow> goodAsBeing a"
    "culpable motion"
    "\<forall> a. culpable a \<longrightarrow> \<not> orderly a"
  shows "((explains first motion \<and> explains creature flaw) \<and> \<not> explains first flaw) \<and> (motion \<noteq> flaw \<and> goodAsBeing motion \<and> \<not> orderly motion)"
proof -
 note step = the_motive_power_and_the_condition_of_a_leg_explain_different_aspects_of_the_same_limping_step[where power=first and leg=creature and motion=motion and unevenness=flaw and explains=explains, OF assms(1,2)]
 note good = the_reality_of_a_disordered_act_does_not_make_its_disorder_good[where transgression=motion and existsAsAct=existsAsAct and goodAsBeing=goodAsBeing and orderly=orderly and culpable=culpable, OF assms(3-6)]
 from step good assms(1,2) show ?thesis by blast
qed

end
