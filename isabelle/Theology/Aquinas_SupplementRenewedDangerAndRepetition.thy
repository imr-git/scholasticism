theory Aquinas_SupplementRenewedDangerAndRepetition
  imports Aquinas_SupplementSitesAndFacultiesOfAnointing
begin

lemma the_nonrepetition_of_an_altars_consecration_transfers_to_people_only_if_permanence_follows_dignity_of_the_recipient:
  fixes altar person :: "'e"
    and moreDignified :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and mayRepeat :: "'e \<Rightarrow> bool"
  assumes "moreDignified person altar"
      "\<not> mayRepeat altar"
      "(\<forall> x y. moreDignified x y \<longrightarrow> \<not> mayRepeat y \<longrightarrow> \<not> mayRepeat x)"
  shows "\<not> mayRepeat person"
  using assms by blast

lemma the_word_final_excludes_repetition_if_it_identifies_the_actual_last_occasion:
  fixes occasion :: "'e"
    and namedFinal trulyLast canBeFollowed :: "'e \<Rightarrow> bool"
  assumes "namedFinal occasion"
      "(\<forall> x. namedFinal x \<longrightarrow> trulyLast x)"
      "(\<forall> x. trulyLast x \<longrightarrow> \<not> canBeFollowed x)"
  shows "\<not> canBeFollowed occasion"
  using assms by blast

lemma a_recurrent_need_for_treatment_supplies_the_ground_for_repetition_under_the_medical_analogy:
  fixes rite :: "'e"
    and followsMedicinalPattern needCanRecur repeatable :: "'e \<Rightarrow> bool"
  assumes "followsMedicinalPattern rite"
      "needCanRecur rite"
      "(\<forall> x. followsMedicinalPattern x \<longrightarrow> needCanRecur x \<longrightarrow> repeatable x)"
  shows "repeatable rite"
  using assms by blast

lemma enduring_consecration_of_the_altar_and_the_absence_of_character_in_anointing_break_the_comparison:
  fixes altarRite oilRite :: "'e"
    and hasPermanentConsecration deputes confersCharacter :: "'e \<Rightarrow> bool"
  assumes "hasPermanentConsecration altarRite"
      "\<not> deputes oilRite"
      "(\<forall> x. confersCharacter x \<longrightarrow> deputes x)"
  shows "hasPermanentConsecration altarRite \<and> \<not> confersCharacter oilRite"
  using assms a_purely_remedial_rite_does_not_imprint_a_character by metis

lemma a_prudent_estimate_of_near_death_can_be_true_as_an_estimate_while_the_occasion_is_not_actually_last:
  fixes first laterOccasion :: "'e"
    and estimatedFinal :: "'e \<Rightarrow> bool"
    and follows :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "estimatedFinal first"
      "follows laterOccasion first"
  shows "\<not> ((\<forall> x. estimatedFinal x \<longrightarrow> \<not> ((\<exists> y. follows y x))))"
  using assms by blast

lemma one_illness_allows_at_most_one_anointing_only_if_disease_identity_alone_determines_the_occasion:
  fixes first second :: "'e"
    and diseaseOf :: "'e \<Rightarrow> 'f"
  assumes "diseaseOf first = diseaseOf second"
      "(\<forall> x y. diseaseOf x = diseaseOf y \<longrightarrow> x = y)"
  shows "first = second"
  using assms by blast

lemma permission_at_two_distinct_stages_does_not_imply_permission_at_every_moment_during_one_illness:
  fixes eligible :: "nat \<Rightarrow> bool"
  assumes "eligible 0 \<and> eligible 2"
      "\<not> eligible 1"
  shows "((\<exists> t u. t \<noteq> u \<and> eligible t \<and> eligible u)) \<and> \<not> ((\<forall> t. eligible t))"
  proof
    show "\<exists>t u. t \<noteq> u \<and> eligible t \<and> eligible u" by (intro exI[of _ 0] exI[of _ 2]) (use assms in simp)
    show "\<not> (\<forall>t. eligible t)" using assms by blast
  qed

lemma new_remnants_during_a_prolonged_illness_can_restore_a_reason_for_the_remedy:
  fixes laterStage :: "'e"
    and sameUnderlyingIllness newRemnants newReason :: "'e \<Rightarrow> bool"
  assumes "sameUnderlyingIllness laterStage"
      "newRemnants laterStage"
      "(\<forall> s. newRemnants s \<longrightarrow> newReason s)"
  shows "sameUnderlyingIllness laterStage \<and> newReason laterStage"
  using assms by blast

datatype crisis_at_anointing = OutsideDanger | UntreatedDanger | TreatedDanger
datatype change_in_crisis = EntersDanger | ReceivesAnointing | LeavesDanger

fun change_crisis where
  "change_crisis s LeavesDanger = OutsideDanger" |
  "change_crisis OutsideDanger EntersDanger = UntreatedDanger" |
  "change_crisis UntreatedDanger ReceivesAnointing = TreatedDanger" |
  "change_crisis s e = s"
definition eligible_within_illness where "eligible_within_illness s \<longleftrightarrow> s = UntreatedDanger"

lemma repetition_requires_an_intervening_end_to_the_treated_crisis_within_one_continuing_illness:
  "(\<forall>e. \<not> eligible_within_illness (change_crisis TreatedDanger e)) \<and>
   eligible_within_illness (change_crisis (change_crisis TreatedDanger LeavesDanger) EntersDanger) \<and>
   (\<forall>e f. eligible_within_illness (change_crisis (change_crisis TreatedDanger e) f) \<longrightarrow>
      e = LeavesDanger \<and> f = EntersDanger)"
proof -
  have first: "\<not> eligible_within_illness (change_crisis TreatedDanger e)" for e
    by (cases e) (simp_all add: eligible_within_illness_def)
  have unique: "eligible_within_illness (change_crisis (change_crisis TreatedDanger e) f) \<Longrightarrow>
      e = LeavesDanger \<and> f = EntersDanger" for e f
    by (cases e; cases f; simp add: eligible_within_illness_def)
  show ?thesis using first unique by (auto simp: eligible_within_illness_def)
qed

end
