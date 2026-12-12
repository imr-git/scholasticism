theory Aquinas_SupplementMinisterAndWitness
  imports Aquinas_SupplementJudicialAuthorityAndDelegation Lombard_Mercy_Tribunal_And_Manifestation_Arguments
begin

lemma matthews_angelic_attendance_yields_judicial_office_only_if_all_attendants_have_that_office:
  fixes angel :: "'person"
    and attends judges :: "'person \<Rightarrow> bool"
  assumes "attends angel"
    "\<forall> p. attends p \<longrightarrow> judges p"
  shows "judges angel"
  using assms by auto

lemma the_name_thrones_points_to_final_assessors_only_if_the_two_judicial_offices_are_the_same:
  fixes angel :: "'person"
    and throne servesJudgment finalAssessor :: "'person \<Rightarrow> bool"
  assumes "throne angel"
    "\<forall> p. throne p \<longrightarrow> servesJudgment p"
    "\<forall> p. servesJudgment p \<longrightarrow> finalAssessor p"
  shows "finalAssessor angel"
  using assms by auto

lemma equality_of_reward_would_transfer_every_office_only_if_reward_alone_determined_office:
  fixes human angel :: "'person"
    and reward :: "'person \<Rightarrow> nat"
    and office :: "'person \<Rightarrow> bool"
  assumes "reward human = reward angel"
    "office human"
    "\<forall> p q. reward p = reward q \<longrightarrow> office p \<longrightarrow> office q"
  shows "office angel"
  using assms(1,2) assms(3)[rule_format, of human angel] by blast

lemma the_requirement_of_human_conformity_excludes_an_angel_from_the_assessors_office:
  fixes angel :: "'person"
    and human visibleAssessor :: "'person \<Rightarrow> bool"
  assumes "\<not> human angel"
    "\<forall> a. visibleAssessor a \<longrightarrow> human a"
  shows "\<not> visibleAssessor angel"
  using assms by auto

lemma the_angels_gathering_of_scandals_assigns_a_ministry_distinct_from_the_assessors_office:
  fixes angel :: "'person"
    and gathers minister assessor :: "'person \<Rightarrow> bool"
  assumes "gathers angel"
    "\<forall> a. gathers a \<longrightarrow> minister a"
    "\<forall> a. minister a \<longrightarrow> \<not> assessor a"
  shows "minister angel \<and> \<not> assessor angel"
  using assms by auto

lemma angelic_consent_can_remain_after_the_requirement_of_visible_human_conformity_excludes_assessorship:
  fixes angel :: "'person"
    and human assessor approves :: "'person \<Rightarrow> bool"
  assumes "\<not> human angel"
    "\<forall> p. assessor p \<longrightarrow> human p"
    "approves angel"
  shows "approves angel \<and> \<not> (\<forall> p. approves p \<longrightarrow> assessor p)"
  using angelic_approval_is_distinct_from_the_human_office_of_visible_assessor[where angel=angel and visibleHumanForm=human and assessor=assessor and approves=approves] assms by blast

lemma guardian_witnesses_can_attend_the_judgment_while_another_attendant_is_the_assessor:
  fixes assessor guardian :: "'person"
    and attends hasOffice :: "'person \<Rightarrow> bool"
  assumes "attends assessor \<and> attends guardian"
    "hasOffice assessor \<and> \<not> hasOffice guardian"
  shows "\<not> (\<forall> p. attends p \<longrightarrow> hasOffice p) \<and> assessor \<noteq> guardian"
  using a_common_attendance_does_not_preclude_a_distinctive_function_assigned_to_one_order[where lower=assessor and other=guardian and attends=attends and particularOffice=hasOffice] assms by blast

lemma one_governmental_title_can_designate_executing_providence_without_designating_an_assessor_of_the_final_human_court:
  fixes governance lastJudgment :: "'kind"
    and angelMinisters needsHumanAssessor :: "'kind \<Rightarrow> bool"
  assumes "angelMinisters governance \<and> \<not> needsHumanAssessor governance"
    "needsHumanAssessor lastJudgment"
  shows "governance \<noteq> lastJudgment \<and> \<not> (\<forall> k. angelMinisters k \<longrightarrow> needsHumanAssessor k)"
  using assms by auto

lemma equality_in_essential_reward_does_not_make_equality_in_every_additional_office_necessary:
  fixes saint angel :: "'person"
    and essential :: "'person \<Rightarrow> nat"
    and additional :: "'person \<Rightarrow> bool"
  assumes "essential saint = essential angel"
    "additional saint \<and> \<not> additional angel"
  shows "\<not> (\<forall> p q. essential p = essential q \<longrightarrow> (additional p \<longleftrightarrow> additional q))"
  using assms by blast

lemma abolition_of_every_kind_of_precedence_would_exclude_any_later_execution_of_a_sentence_by_a_subordinate_agent:
  fixes demon :: "'person"
    and precedes executes :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. \<not> precedes p"
    "\<forall> p. executes p \<longrightarrow> precedes p"
  shows "\<not> executes demon"
  using assms by auto

lemma greater_guilt_disqualifies_an_agent_only_if_the_assigned_role_must_be_deserved_by_comparative_merit:
  fixes humanGuilt demonicGuilt :: "nat"
    and executes :: "bool"
  assumes "humanGuilt < demonicGuilt"
    "executes \<longrightarrow> demonicGuilt \<le> humanGuilt"
  shows "\<not> executes"
  using assms by arith

lemma the_parallel_between_suggestions_of_good_and_evil_excludes_all_intermediaries_only_if_it_holds_for_every_part_of_recompense:
  fixes mediatedReward mediatedPenalty :: "bool"
  assumes "\<not> mediatedReward"
    "mediatedPenalty \<longrightarrow> mediatedReward"
  shows "\<not> mediatedPenalty"
  using assms by auto

lemma the_proposed_penal_subjection_depends_on_an_analogy_between_previous_consent_and_its_consequence:
  fixes person :: "'person"
    and consent subjected fitting :: "'person \<Rightarrow> bool"
  assumes "consent person"
    "\<forall> p. consent p \<longrightarrow> subjected p"
    "\<forall> p. subjected p \<longrightarrow> fitting p"
  shows "subjected person \<and> fitting person"
  using assms by auto

lemma a_fitting_consequence_for_the_subject_does_not_imply_merit_in_the_agent_who_would_execute_it:
  fixes caseAtIssue :: "'kind"
    and fittingToRecipient meritedByAgent :: "'kind \<Rightarrow> bool"
  assumes "fittingToRecipient caseAtIssue \<and> \<not> meritedByAgent caseAtIssue"
  shows "\<not> (\<forall> c. fittingToRecipient c \<longleftrightarrow> meritedByAgent c)"
  using assms by auto

lemma the_end_of_peer_rule_admits_both_of_the_cross_order_cases_reported_by_lombard:
  shows "(\<exists> (office::bool \<Rightarrow> bool \<Rightarrow> bool). (\<forall> x. \<not> office x x) \<and> office False True) \<and> (\<exists> (office::bool \<Rightarrow> bool \<Rightarrow> bool). (\<forall> x. \<not> office x x) \<and> \<not> office False True)"
  using the_end_of_all_peer_rule_has_models_with_and_without_a_cross_order_office by blast

lemma exercising_a_subordinate_penal_office_can_increase_an_agents_own_suffering_under_the_authors_association_rule:
  fixes original additional :: "nat"
  assumes "0 < additional"
  shows "original < original + additional \<and> \<not> original + additional \<le> original"
  using assms by arith

lemma the_end_of_power_directing_towards_an_end_does_not_exclude_an_order_maintaining_an_attained_end:
  fixes finalState :: "'kind"
    and directs preserves pending :: "'kind \<Rightarrow> bool"
  assumes "\<not> pending finalState"
    "\<forall> s. directs s \<longrightarrow> pending s"
    "preserves finalState"
  shows "preserves finalState \<and> \<not> directs finalState"
  using assms by auto

lemma loss_of_merit_does_not_erase_the_natural_good_distinguished_in_the_dionysian_account:
  fixes subject :: "'person"
    and demon hasNature orientation essentiallyEvil guilty :: "'person \<Rightarrow> bool"
  assumes "demon subject \<and> guilty subject"
    "\<forall> x. demon x \<longrightarrow> hasNature x"
    "\<forall> x. hasNature x \<longrightarrow> orientation x"
    "\<forall> x. essentiallyEvil x \<longrightarrow> \<not> orientation x"
  shows "guilty subject \<and> \<not> essentiallyEvil subject"
  using a_demon_is_not_evil_by_nature[where demon=demon and hasNature=hasNature and naturalOrientation=orientation and essentiallyEvil=essentiallyEvil] assms by blast

lemma immediate_essential_recompense_can_coexist_with_mediated_additional_goods_or_penalties:
  fixes principal secondary :: "'kind"
    and immediate mediated :: "'kind \<Rightarrow> bool"
  assumes "immediate principal \<and> \<not> mediated principal"
    "mediated secondary"
  shows "principal \<noteq> secondary \<and> \<not> (\<forall> k. \<not> mediated k)"
  using assms by auto

lemma an_exclusive_scope_for_the_twelve_tribes_would_leave_a_nonmember_outside_the_assembly:
  fixes outsider :: "'person"
    and tribe attends :: "'person \<Rightarrow> bool"
  assumes "\<not> tribe outsider"
    "\<forall> p. attends p \<longrightarrow> tribe p"
  shows "\<not> (\<forall> p. attends p)"
  using assms by auto

lemma excluding_the_wicked_from_the_judgment_would_exclude_their_presence_only_if_both_expressions_had_one_sense:
  fixes sinner :: "'person"
    and impious risesInJudgment attends :: "'person \<Rightarrow> bool"
  assumes "impious sinner"
    "\<forall> p. impious p \<longrightarrow> \<not> risesInJudgment p"
    "\<forall> p. attends p \<longrightarrow> risesInJudgment p"
  shows "\<not> attends sinner"
  using assms by auto

lemma attendance_would_be_unnecessary_for_a_child_only_if_examination_of_personal_merit_were_its_sole_end:
  fixes child :: "'person"
    and hasPersonalMerit examination needsAppearance :: "'person \<Rightarrow> bool"
  assumes "\<not> hasPersonalMerit child"
    "\<forall> p. examination p \<longrightarrow> hasPersonalMerit p"
    "\<forall> p. needsAppearance p \<longrightarrow> examination p"
  shows "\<not> needsAppearance child"
  using assms by auto

lemma either_exhaustive_reading_of_living_and_dead_keeps_the_whole_domain_under_the_judge:
  fixes living dead inJurisdiction attends :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. living p \<or> dead p"
    "\<forall> p. living p \<longrightarrow> inJurisdiction p"
    "\<forall> p. dead p \<longrightarrow> inJurisdiction p"
    "\<forall> p. inJurisdiction p \<longrightarrow> attends p"
  shows "\<forall> p. attends p"
  using assms by auto

lemma universal_sight_of_the_coming_judge_requires_universal_attendance_under_the_assembly_reading:
  fixes sees attends :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. sees p"
    "\<forall> p. sees p \<longrightarrow> attends p"
  shows "\<forall> p. attends p"
  using assms by auto

lemma universal_sufficiency_of_the_passion_can_ground_universal_attendance_without_universal_reception_of_its_effect:
  fixes obstructed :: "'person"
    and sufficient impeded hasEffect attends :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. sufficient p"
    "impeded obstructed"
    "\<forall> p. impeded p \<longrightarrow> \<not> hasEffect p"
    "\<forall> p. sufficient p \<longrightarrow> attends p"
  shows "(\<forall> p. attends p) \<and> (\<exists> p. attends p \<and> \<not> hasEffect p)"
  using assms by auto

lemma a_named_set_of_twelve_need_not_exhaust_a_represented_population_that_includes_levi_and_the_nations:
  fixes foreigner :: "'person"
    and listed called represented :: "'person \<Rightarrow> bool"
  assumes "\<not> listed foreigner \<and> called foreigner"
    "\<forall> p. called p \<longrightarrow> represented p"
  shows "represented foreigner \<and> \<not> (\<forall> p. represented p \<longrightarrow> listed p)"
  using assms by auto

lemma the_two_readings_of_the_psalm_leave_presence_distinct_from_judging_and_from_fresh_examination:
  fixes sinner unbeliever :: "'person"
    and attends judges examined :: "'person \<Rightarrow> bool"
  assumes "attends sinner \<and> \<not> judges sinner"
    "attends unbeliever \<and> \<not> examined unbeliever"
  shows "\<not> (\<forall> p. attends p \<longrightarrow> judges p) \<and> \<not> (\<forall> p. attends p \<longrightarrow> examined p)"
  using assms by auto

lemma a_child_can_share_the_common_end_of_witnessing_glory_without_examination_of_personal_merits:
  fixes child :: "'person"
    and seesGlory attends hasPersonalActs examined :: "'person \<Rightarrow> bool"
  assumes "seesGlory child"
    "\<forall> p. seesGlory p \<longrightarrow> attends p"
    "\<not> hasPersonalActs child"
    "\<forall> p. examined p \<longrightarrow> hasPersonalActs p"
  shows "attends child \<and> \<not> examined child"
  using assms by auto

end
