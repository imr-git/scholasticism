theory Confession_Disputed
  imports Faith_And_Merit_Disputed Faith_Confession
begin

lemma an_exclusive_assignment_of_all_confession_to_penance_would_exclude_faith:
  fixes confession belongsToPenance belongsToFaith :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. confession a \<longrightarrow> belongsToPenance a"
    "\<forall> a. belongsToPenance a \<longrightarrow> \<not> belongsToFaith a"
  shows "\<forall> a. confession a \<longrightarrow> \<not> belongsToFaith a"
  using assms by blast

lemma resistance_to_fear_explains_why_courage_is_involved_in_confession:
  fixes perseveresDespiteFear exercisesCourage professes :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "professes witness"
    "perseveresDespiteFear witness"
    "\<forall> a. perseveresDespiteFear a \<longrightarrow> exercisesCourage a"
  shows "\<exists> a. professes a \<and> exercisesCourage a"
  using assms by blast

lemma being_prompted_by_faith_does_not_by_itself_mark_an_act_as_faiths_proper_expression:
  fixes promptedByFaith properActOfFaith :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "promptedByFaith work"
    "\<not> properActOfFaith work"
  shows "\<not> (\<forall> a. promptedByFaith a \<longrightarrow> properActOfFaith a)"
  using assms by blast

lemma the_gloss_reads_pauls_work_of_faith_as_profession:
  fixes properWork :: "'a \<Rightarrow> bool"
    and glossedWork confession :: "'a"
  assumes "properWork glossedWork"
    "glossedWork = confession"
  shows "properWork confession"
  using assms by simp

datatype confession_kind = Profession_Of_Belief | Thanksgiving | Acknowledging_Sin
datatype confession_end = Declaring_Belief | Honoring_God | Remission_Of_Fault

fun end_of_confession where
  "end_of_confession Profession_Of_Belief = Declaring_Belief"
| "end_of_confession Thanksgiving = Honoring_God"
| "end_of_confession Acknowledging_Sin = Remission_Of_Fault"

lemma the_three_scriptural_uses_of_confession_are_distinguished_by_their_ends:
  "(\<forall>a b. end_of_confession a = end_of_confession b \<longrightarrow> a = b) \<and> (\<forall>e. \<exists>a. end_of_confession a = e)"
proof
  show "\<forall>a b. end_of_confession a = end_of_confession b \<longrightarrow> a = b"
    by (metis end_of_confession.simps confession_end.distinct confession_kind.exhaust)
  show "\<forall>e. \<exists>a. end_of_confession a = e"
    by (metis end_of_confession.simps confession_end.exhaust)
qed

lemma removing_fear_and_directly_eliciting_confession_are_distinct_causal_roles:
  fixes removesImpediment directlyElicits :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and faith courage :: "'v"
    and act :: "'a"
  assumes "removesImpediment courage act"
    "directlyElicits faith act"
    "\<not> directlyElicits courage act"
  shows "directlyElicits faith act \<and> \<not> (\<forall> v. removesImpediment v act \<longrightarrow> directlyElicits v act)"
  using assms by blast

lemma faith_can_command_another_virtues_act_without_eliciting_it_directly:
  fixes commandedByFaith elicitedByFaith :: "'a \<Rightarrow> bool"
    and goodWork confession :: "'a"
  assumes "commandedByFaith goodWork \<and> \<not> elicitedByFaith goodWork"
    "elicitedByFaith confession"
  shows "elicitedByFaith confession \<and> \<not> (\<forall> a. commandedByFaith a \<longrightarrow> elicitedByFaith a)"
  using assms by blast

lemma interior_union_with_divine_truth_can_occur_without_exterior_profession:
  fixes unitedToTruth confessesOutwardly :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "unitedToTruth believer"
    "\<not> confessesOutwardly believer"
  shows "\<not> (\<forall> p. unitedToTruth p \<longrightarrow> confessesOutwardly p)"
  using assms by blast

lemma restricting_public_profession_to_teachers_would_release_every_other_believer:
  fixes owesProfession holdsTeachingOffice :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "\<forall> p. owesProfession p \<longrightarrow> holdsTeachingOffice p"
    "\<not> holdsTeachingOffice learner"
  shows "\<not> owesProfession learner"
  using assms by blast

lemma a_rule_against_every_disturbance_would_exclude_profession_on_some_occasions:
  fixes speakingDisturbs owesProfession :: "'o \<Rightarrow> bool"
    and occasion :: "'o"
  assumes "speakingDisturbs occasion"
    "\<forall> c. speakingDisturbs c \<longrightarrow> \<not> owesProfession c"
  shows "\<not> (\<forall> c. owesProfession c)"
  using assms by blast

lemma romans_assigns_the_mouth_a_role_in_confession_ordered_to_salvation:
  fixes orderedTo :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and belief confession :: "'a"
    and justice salvation :: "'e"
  assumes "orderedTo belief justice"
    "orderedTo confession salvation"
    "belief \<noteq> confession"
  shows "\<exists> a b. a \<noteq> b \<and> orderedTo a justice \<and> orderedTo b salvation"
  using assms by blast

lemma an_interior_act_can_leave_a_further_obligation_to_a_neighbor_unfulfilled:
  fixes inwardUnion neighborNeedsWitness mustConfess :: "'o \<Rightarrow> bool"
    and occasion :: "'o"
  assumes "inwardUnion occasion"
    "neighborNeedsWitness occasion"
    "\<forall> c. neighborNeedsWitness c \<longrightarrow> mustConfess c"
  shows "\<exists> c. inwardUnion c \<and> mustConfess c"
  using assms by blast

lemma an_exceptional_duty_to_confirm_others_can_extend_beyond_the_teaching_office:
  fixes appointedTeacher calledInNecessity owesProfession :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "\<not> appointedTeacher learner"
    "calledInNecessity learner"
    "\<forall> p. calledInNecessity p \<longrightarrow> owesProfession p"
  shows "\<not> (\<forall> p. owesProfession p \<longrightarrow> appointedTeacher p)"
  using assms by blast

lemma disturbance_cannot_alone_decide_a_case_in_which_profession_is_necessary:
  fixes unsettles servesFaith mustSpeak :: "'o \<Rightarrow> bool"
    and occasion :: "'o"
  assumes "unsettles occasion"
    "servesFaith occasion"
    "servesFaith occasion \<longrightarrow> mustSpeak occasion"
  shows "\<not> (\<forall> c. unsettles c \<longrightarrow> \<not> mustSpeak c)"
  using assms by blast

end
