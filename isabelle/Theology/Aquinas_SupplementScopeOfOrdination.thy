theory Aquinas_SupplementScopeOfOrdination
  imports Aquinas_SupplementRelativeSignAndBaptism
begin

lemma a_decretal_comparing_two_difficult_dispensations_excludes_all_authority_only_if_difficulty_means_impossibility:
  fixes caseAtIssue :: "'e"
    and difficult impossible :: "'e \<Rightarrow> bool"
  assumes "difficult caseAtIssue"
      "(\<forall> x. difficult x \<longrightarrow> impossible x)"
  shows "impossible caseAtIssue"
  using assms by blast

lemma canonical_authorship_alone_excludes_dispensation_only_if_every_apostolic_rule_is_so_established_that_it_cannot_be_changed:
  fixes rule :: "'e"
    and inCanon intrinsicallyUnchangeable :: "'e \<Rightarrow> bool"
  assumes "inCanon rule"
      "(\<forall> x. inCanon x \<longrightarrow> intrinsicallyUnchangeable x)"
  shows "intrinsicallyUnchangeable rule"
  using assms by blast

lemma a_rule_about_the_essential_sign_applies_to_an_impediment_only_if_that_impediment_removes_the_operative_sacramental_sign:
  fixes candidate :: "'e"
    and losesEssentialSign validlyReceivesCharacter :: "'e \<Rightarrow> bool"
  assumes "losesEssentialSign candidate"
      "(\<forall> x. losesEssentialSign x \<longrightarrow> \<not> validlyReceivesCharacter x)"
  shows "\<not> validlyReceivesCharacter candidate"
  using assms by blast

lemma a_rule_generally_reasonable_can_be_rationally_suspended_in_a_case_with_materially_different_circumstances:
  fixes ordinary exceptional :: "'e"
    and reasonForRule :: "'e \<Rightarrow> bool"
  assumes "reasonForRule ordinary"
      "\<not> reasonForRule exceptional"
  shows "((\<exists> x. reasonForRule x)) \<and> \<not> ((\<forall> x. reasonForRule x))"
  using assms by blast

lemma the_report_about_lucius_provides_a_counterexample_to_the_claim_that_no_pope_can_dispense:
  fixes bishopOfPalermo :: "'e"
    and coveredByBar receivedDispensation :: "'e \<Rightarrow> bool"
  assumes "coveredByBar bishopOfPalermo \<and> receivedDispensation bishopOfPalermo"
  shows "\<not> ((\<forall> x. coveredByBar x \<longrightarrow> \<not> receivedDispensation x))"
  using assms by blast

lemma the_permission_to_go_as_far_as_subdiaconate_in_necessity_does_not_extend_to_every_higher_order:
  fixes subdiaconate higher :: "'e"
    and reachableUnderCanon :: "'e \<Rightarrow> bool"
  assumes "reachableUnderCanon subdiaconate"
      "\<not> reachableUnderCanon higher"
  shows "((\<exists> x. reachableUnderCanon x)) \<and> \<not> ((\<forall> x. reachableUnderCanon x))"
  using assms by blast

datatype dispensational_office = PapalOffice | EpiscopalOffice
datatype order_grade_for_dispensation = MinorOrderGrade | MajorOrderGrade
fun historically_authorized_in_orders :: "dispensational_office \<Rightarrow> order_grade_for_dispensation \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
 "historically_authorized_in_orders PapalOffice grade religious_service wider_opinion = True" |
 "historically_authorized_in_orders EpiscopalOffice MinorOrderGrade religious_service wider_opinion = True" |
 "historically_authorized_in_orders EpiscopalOffice MajorOrderGrade religious_service wider_opinion = (religious_service \<and> wider_opinion)"
lemma the_ordinary_rule_and_the_reported_wider_view_differ_only_for_bishops_major_orders_and_religious_service:
 "(historically_authorized_in_orders office grade religious_service False \<noteq> historically_authorized_in_orders office grade religious_service True)
  \<longleftrightarrow> office = EpiscopalOffice \<and> grade = MajorOrderGrade \<and> religious_service"
 by (cases office; cases grade) auto

lemma equal_difficulty_of_dispensation_for_valid_and_de_facto_unions_does_not_remove_an_existing_dispensatory_power:
  fixes first second :: "'e"
    and difficulty :: "'e \<Rightarrow> nat"
    and competentToDispense :: "'e \<Rightarrow> bool"
  assumes "difficulty first = difficulty second"
      "competentToDispense second"
  shows "difficulty first = difficulty second \<and> \<not> ((\<forall> x. \<not> competentToDispense x))"
  using assms by blast

lemma authority_over_apostolic_discipline_need_not_extend_to_elements_necessary_for_faith_or_sacraments:
  fixes discipline essential :: "'e"
    and subjectToDispensationByPrimate :: "'e \<Rightarrow> bool"
  assumes "subjectToDispensationByPrimate discipline"
      "\<not> subjectToDispensationByPrimate essential"
  shows "discipline \<noteq> essential"
  using assms by auto

lemma an_irregularity_that_leaves_the_operating_sacramental_sign_intact_does_not_remove_an_essential_condition_for_the_character:
  fixes candidate :: "'e"
    and irregular operatesSacramentally :: "'e \<Rightarrow> bool"
  assumes "irregular candidate \<and> operatesSacramentally candidate"
  shows "\<not> ((\<forall> x. irregular x \<longrightarrow> \<not> operatesSacramentally x))"
  using assms by blast

lemma a_sound_rule_for_the_ordinary_case_does_not_force_the_same_decision_in_a_case_outside_its_grounds:
  fixes caseAtIssue :: "'e"
    and satisfiesOrdinaryGround exceptionReason :: "'e \<Rightarrow> bool"
  assumes "\<not> satisfiesOrdinaryGround caseAtIssue \<and> exceptionReason caseAtIssue"
  shows "\<not> ((\<forall> x. exceptionReason x \<longrightarrow> satisfiesOrdinaryGround x))"
  using assms by blast

end
