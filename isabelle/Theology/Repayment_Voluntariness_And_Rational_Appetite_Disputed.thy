theory Repayment_Voluntariness_And_Rational_Appetite_Disputed
  imports The_Habit_Of_Justice_And_Its_Relation_To_Another_Disputed Moral_Voluntary Moral_Cardinal_Virtues
begin

lemma equating_every_kind_of_usefulness_would_exclude_an_owed_deed_from_virtuous_acts_on_the_objectors_reading_of_luke:
  fixes useful virtuous :: "'a \<Rightarrow> bool"
    and owedAct :: "'a"
  assumes "\<not> useful owedAct"
    "\<forall> a. virtuous a \<longrightarrow> useful a"
  shows "\<not> virtuous owedAct"
  using assms by blast

lemma if_every_kind_of_necessity_excluded_merit_an_obligatory_payment_would_fail_the_objectors_test_for_virtue:
  fixes necessitated meritorious virtuous :: "'a \<Rightarrow> bool"
    and payment :: "'a"
  assumes "necessitated payment"
    "\<forall> a. necessitated a \<longrightarrow> \<not> meritorious a"
    "\<forall> a. virtuous a \<longrightarrow> meritorious a"
  shows "\<not> virtuous payment"
  using assms by blast

lemma classifying_every_external_operation_under_making_would_remove_an_external_just_work_from_the_domain_of_moral_action:
  fixes external productive practical :: "'a \<Rightarrow> bool"
    and justWork :: "'a"
  assumes "external justWork"
    "\<forall> a. external a \<longrightarrow> productive a"
    "\<forall> a. productive a \<longrightarrow> \<not> practical a"
  shows "\<not> practical justWork"
  using assms by blast

lemma justice_has_a_determinate_task_in_the_fourfold_division_invoked_by_gregory:
  "\<exists>a. chief_virtue a = Moral_Cardinal_Virtues.Justice \<and>
    (\<forall>b. chief_virtue b = Moral_Cardinal_Virtues.Justice \<longrightarrow> b = a)"
  by (rule four_tasks_distinguish_four_virtues)

lemma exact_repayment_removes_the_shortfall_without_adding_a_surplus_to_the_creditors_claim:
  fixes owed paid extra :: nat
  assumes "owed = paid"
  shows "owed - paid = 0 \<and> paid - owed = 0 \<and> (paid + extra) - owed = extra"
  using assms by simp

lemma a_payment_willed_from_within_can_be_obligatory_without_being_coerced:
  fixes elicited fromInclination coerced obligatory :: "'a \<Rightarrow> bool"
    and payment :: "'a"
  assumes "\<forall> a. elicited a \<longrightarrow> fromInclination a"
    "\<forall> a. coerced a \<longrightarrow> \<not> fromInclination a"
    "elicited payment"
    "obligatory payment"
  shows "obligatory payment \<and> \<not> coerced payment"
proof
  show "obligatory payment" by (rule assms(4))
  show "\<not> coerced payment" using assms(1,2,3) by (rule elicited_willing_excludes_coercion)
qed

lemma making_an_object_and_deciding_its_just_delivery_to_a_recipient_can_belong_to_distinct_acts:
  fixes makes :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and delivers :: "'a \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool"
    and production transfer :: "'a"
    and object :: "'g"
    and recipient :: "'p"
  assumes "makes production object"
    "delivers transfer object recipient"
    "\<not> delivers production object recipient"
  shows "makes production object \<and> delivers transfer object recipient \<and> production \<noteq> transfer"
  using assms by metis

lemma taking_truth_univocally_as_an_intellectual_act_would_place_every_instance_so_named_in_intellect:
  fixes calledTruth :: "'h \<Rightarrow> bool"
    and seat :: "'h \<Rightarrow> 'p"
    and justice :: "'h"
    and intellect will :: "'p"
  assumes "calledTruth justice"
    "\<forall> h. calledTruth h \<longrightarrow> seat h = intellect"
    "intellect \<noteq> will"
  shows "seat justice \<noteq> will"
  using assms by metis

lemma assigning_a_virtue_to_the_power_comparing_two_terms_would_place_justice_in_reason:
  fixes comparingPower seat :: "'h \<Rightarrow> 'p"
    and justice :: "'h"
    and reason :: "'p"
  assumes "comparingPower justice = reason"
    "\<forall> h. seat h = comparingPower h"
  shows "seat justice = reason"
  using assms by metis

lemma restricting_participation_in_reason_to_two_sensitive_powers_would_exclude_the_will_as_a_seat_of_moral_virtue:
  fixes participates seatsMoralVirtue :: "'p \<Rightarrow> bool"
    and will irascible concupiscible :: "'p"
  assumes "\<forall> p. seatsMoralVirtue p \<longrightarrow> participates p"
    "\<forall> p. participates p \<longrightarrow> p = irascible \<or> p = concupiscible"
    "will \<noteq> irascible \<and> will \<noteq> concupiscible"
  shows "\<not> seatsMoralVirtue will"
  using assms by blast

lemma anselms_requirement_that_rectitude_be_kept_for_its_own_sake_excludes_a_merely_accidental_outward_conformity:
  fixes outwardlyRight keptForItself anselmianJustice :: "'a \<Rightarrow> bool"
    and conformity :: "'a"
  assumes "outwardlyRight conformity \<and> \<not> keptForItself conformity"
    "\<forall> a. anselmianJustice a \<longrightarrow> keptForItself a"
  shows "outwardlyRight conformity \<and> \<not> anselmianJustice conformity"
  using assms by blast

lemma a_name_taken_from_rational_truth_can_extend_to_a_will_conformed_to_the_judgment:
  fixes trueJudgment :: "'j \<Rightarrow> bool"
    and conforms :: "'a \<Rightarrow> 'j \<Rightarrow> bool"
    and carriesNameOfTruth :: "'a \<Rightarrow> bool"
    and appraisal :: "'j"
    and choice :: "'a"
  assumes "trueJudgment appraisal"
    "conforms choice appraisal"
    "\<forall> a j. trueJudgment j \<longrightarrow> conforms a j \<longrightarrow> carriesNameOfTruth a"
  shows "carriesNameOfTruth choice"
  using assms by blast

lemma a_will_following_a_rational_appraisal_can_choose_the_due_relation_apprehended_by_reason:
  fixes appraised chosen :: "'p \<Rightarrow> 'd"
    and appropriate :: "'d \<Rightarrow> bool"
    and agent :: "'p"
  assumes "appropriate (appraised agent)"
    "chosen agent = appraised agent"
  shows "appropriate (chosen agent)"
  using assms by metis

lemma the_scope_of_appetite_participating_in_reason_includes_the_will_as_a_rational_appetite:
  fixes appetite obeysReason possibleSeat :: "'p \<Rightarrow> bool"
    and will :: "'p"
  assumes "appetite will"
    "\<forall> p. appetite p \<longrightarrow> obeysReason p"
    "\<forall> p. obeysReason p \<longrightarrow> possibleSeat p"
  shows "possibleSeat will"
  using assms by blast

end
