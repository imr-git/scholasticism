theory The_Ground_Of_A_Penalty_And_The_Person_Who_Bears_It
  imports Moral_Voluntary The_Generality_Of_Civil_Rules_Public_Capacity_And_The_Acts_Of_Virtue Ezekiel_And_Augustine_On_Anothers_Fault
begin

lemma the_three_orders_of_accountability_do_not_require_every_fault_to_receive_a_civil_penalty:
  fixes publicDeed privateDeed :: "'a"
    and divineJudgment vice civilPenalty :: "'a \<Rightarrow> bool"
  assumes "civilPenalty publicDeed \<and> vice publicDeed"
    "divineJudgment privateDeed \<and> \<not> civilPenalty privateDeed"
    "\<forall> a. divineJudgment a \<longrightarrow> vice a"
  shows "(\<exists> a. civilPenalty a \<and> vice a) \<and> \<not> (\<forall> a. vice a \<longrightarrow> civilPenalty a)"
proof -
  note w = a_deed_that_providence_judges_while_civil_law_leaves_it_unpunished_exhibits_a_vice_beyond_civil_prohibition[where deed=privateDeed and providentiallyJudged=divineJudgment and vice=vice and civillyPunished=civilPenalty, OF assms(2,3)]
  from w assms(1) show ?thesis by blast
qed

lemma remorse_or_loss_of_reputation_can_follow_a_chosen_wrong_without_being_the_object_the_agent_chose:
  fixes act :: "'a"
    and remorse dishonor :: "'e"
    and chosen :: "'a \<Rightarrow> bool"
    and follows sought unwanted :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "chosen act"
    "follows act remorse \<and> follows act dishonor"
    "unwanted act remorse \<and> unwanted act dishonor"
    "\<forall> a e. unwanted a e \<longrightarrow> \<not> sought a e"
  shows "(chosen act \<and> follows act remorse \<and> \<not> sought act remorse) \<and> (follows act dishonor \<and> \<not> sought act dishonor) \<and> \<not> (\<forall> a e. chosen a \<longrightarrow> follows a e \<longrightarrow> sought a e)"
  using assms by blast

lemma an_obstruction_of_sight_and_the_loss_of_the_visual_principle_differ_in_the_kind_of_repair_the_analogy_allows:
  fixes obstructed destroyed :: "'e"
    and principlePresent obstruction internalRepair divinelyReparable :: "'e \<Rightarrow> bool"
  assumes "principlePresent obstructed \<and> obstruction obstructed"
    "\<forall> e. principlePresent e \<longrightarrow> obstruction e \<longrightarrow> internalRepair e"
    "\<not> principlePresent destroyed"
    "\<forall> e. internalRepair e \<longrightarrow> principlePresent e"
    "divinelyReparable destroyed"
  shows "(internalRepair obstructed \<and> principlePresent obstructed) \<and> (\<not> internalRepair destroyed \<and> divinelyReparable destroyed) \<and> obstructed \<noteq> destroyed"
  using assms by metis

lemma the_finitude_of_the_created_end_and_of_the_creatures_actual_turning_are_two_premises_of_the_measure_of_positive_pain:
  fixes act :: "'a"
    and objectOf :: "'a \<Rightarrow> 'o"
    and finiteGood :: "'o \<Rightarrow> bool"
    and finiteTurn finitePositive lostInfinite :: "'a \<Rightarrow> bool"
  assumes "finiteGood (objectOf act)"
    "finiteTurn act"
    "\<forall> a. finiteGood (objectOf a) \<longrightarrow> finiteTurn a \<longrightarrow> finitePositive a"
    "lostInfinite act"
  shows "(finiteGood (objectOf act) \<and> finiteTurn act \<and> finitePositive act) \<and> lostInfinite act"
  using assms by blast

lemma a_burden_accepted_to_restore_justice_can_be_voluntary_in_the_circumstances_and_unwanted_considered_in_itself:
  fixes reparation abstracted :: "'s"
    and burden :: "'a"
    and chooses refuses :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and restoresJustice satisfactory :: "'a \<Rightarrow> bool"
  assumes "chooses reparation burden"
    "refuses abstracted burden"
    "\<forall> s a. refuses s a \<longrightarrow> \<not> chooses s a"
    "restoresJustice burden"
    "\<forall> a. chooses reparation a \<longrightarrow> restoresJustice a \<longrightarrow> satisfactory a"
  shows "(chooses reparation burden \<and> \<not> chooses abstracted burden \<and> reparation \<noteq> abstracted) \<and> satisfactory burden"
proof -
  note h = fear_changes_the_circumstances_of_choice[where storm=reparation and calm=abstracted and throwCargo=burden and chooses=chooses and refuses=refuses, OF assms(1-3)]
  from h assms(4,5) show ?thesis by blast
qed

lemma the_two_wordings_of_nathans_explanation_share_the_pardon_and_subsequent_loss_while_only_one_explicitly_names_the_enemies_reaction:
  fixes latin alternate :: "'r"
    and pardoned laterLoss mentionsEnemies namesContempt :: "'r \<Rightarrow> bool"
  assumes "pardoned latin \<and> laterLoss latin \<and> pardoned alternate \<and> laterLoss alternate"
    "mentionsEnemies latin"
    "namesContempt alternate \<and> \<not> mentionsEnemies alternate"
  shows "(pardoned latin \<and> laterLoss latin \<and> mentionsEnemies latin) \<and> (pardoned alternate \<and> laterLoss alternate \<and> namesContempt alternate) \<and> \<not> (\<forall> r. pardoned r \<longrightarrow> laterLoss r \<longrightarrow> mentionsEnemies r)"
  using assms by blast

lemma augustines_conditional_about_just_punishment_needs_a_further_premise_to_explain_this_penalty_and_does_not_establish_that_every_imposition_is_just:
  fixes inherited other :: "'e"
    and penalty just fromFault imposedByUnjust :: "'e \<Rightarrow> bool"
  assumes "penalty inherited"
    "\<forall> e. penalty e \<longrightarrow> just e \<longrightarrow> fromFault e"
    "\<forall> e. penalty e \<longrightarrow> \<not> just e \<longrightarrow> imposedByUnjust e"
    "\<not> imposedByUnjust inherited"
    "penalty other \<and> \<not> just other"
  shows "(just inherited \<and> fromFault inherited) \<and> \<not> (\<forall> e. penalty e \<longrightarrow> just e)"
  using assms by blast

lemma the_man_and_his_parents_can_have_committed_actual_faults_without_those_faults_explaining_the_congenital_condition:
  fixes child parent :: "'p"
    and blind hasCommitted :: "'p \<Rightarrow> bool"
    and faultExplains :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "blind child"
    "\<not> faultExplains child child \<and> \<not> faultExplains parent child"
    "hasCommitted child \<and> hasCommitted parent"
  shows "(hasCommitted child \<and> hasCommitted parent \<and> \<not> (faultExplains child child \<or> faultExplains parent child)) \<and> \<not> (\<forall> p. blind p \<longrightarrow> faultExplains p p)"
proof -
  note h = the_man_born_blind_refutes_the_disciples_disjunction_of_a_personal_offense_and_a_parental_offense_as_the_cause_of_every_such_condition[where child=child and parent=parent and blind=blind and faultExplains=faultExplains, OF assms(1,2)]
  from h assms(3) show ?thesis by blast
qed

lemma the_manifestation_of_divine_works_after_healing_and_its_being_the_purpose_of_that_healing_are_distinct_readings_of_john:
  fixes purposeOnly consequenceOnly :: "'c"
    and manifests intended knowledge good :: "'c \<Rightarrow> bool"
  assumes "manifests purposeOnly \<and> manifests consequenceOnly"
    "intended purposeOnly \<and> \<not> intended consequenceOnly"
    "\<forall> c. manifests c \<longrightarrow> knowledge c"
    "\<forall> c. knowledge c \<longrightarrow> good c"
  shows "(good purposeOnly \<and> intended purposeOnly) \<and> (good consequenceOnly \<and> \<not> intended consequenceOnly) \<and> \<not> (\<forall> c. manifests c \<longrightarrow> intended c)"
  using assms by blast

lemma an_ancestor_and_a_child_born_during_a_household_sanction_can_share_its_outward_scope_without_sharing_responsibility_for_the_fathers_earlier_act:
  fixes father subsequentChild :: "'p"
    and household subjectToDecree participated personallyGuilty :: "'p \<Rightarrow> bool"
  assumes "household father \<and> household subsequentChild"
    "\<forall> p. household p \<longrightarrow> subjectToDecree p"
    "\<not> participated subsequentChild"
    "\<forall> p. personallyGuilty p \<longrightarrow> participated p"
    "personallyGuilty father"
  shows "(subjectToDecree father \<and> personallyGuilty father) \<and> (subjectToDecree subsequentChild \<and> \<not> personallyGuilty subsequentChild) \<and> \<not> (\<forall> p. subjectToDecree p \<longrightarrow> personallyGuilty p)"
  using assms by blast

lemma a_sign_of_future_judgment_can_warn_the_observer_now_before_the_judgment_it_signifies:
  fixes now future :: "'t"
    and sign :: "'s"
    and atTime :: "'s \<Rightarrow> 't \<Rightarrow> bool"
    and futureJudgment :: "'t \<Rightarrow> bool"
    and warns :: "'s \<Rightarrow> 't \<Rightarrow> bool"
  assumes "atTime sign now"
    "futureJudgment future"
    "\<not> futureJudgment now"
    "\<forall> s t. atTime s t \<longrightarrow> warns s t"
  shows "(warns sign now \<and> \<not> futureJudgment now) \<and> (futureJudgment future \<and> now \<noteq> future) \<and> \<not> (\<forall> s t. warns s t \<longrightarrow> futureJudgment t)"
  using assms by metis

end
