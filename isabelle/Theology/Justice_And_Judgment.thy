theory Justice_And_Judgment
  imports Justice_And_Injustice
begin

lemma right_judgment_determines_the_just_in_a_particular_case:
  fixes correct :: "'c \<Rightarrow> 'r \<Rightarrow> bool"
    and due :: "'c \<Rightarrow> 'r"
    and caseInPoint :: "'c"
    and finding :: "'r"
  assumes "correct caseInPoint finding"
    "\<forall> c r. correct c r \<longrightarrow> r = due c"
  shows "\<exists> r. correct caseInPoint r \<and> r = due caseInPoint"
  using assms by blast

record just_judgment =
  just_disposition :: bool
  judicial_authority :: bool
  sound_reason :: bool

definition admissible_judgment :: "just_judgment \<Rightarrow> bool" where
  "admissible_judgment j \<longleftrightarrow>
    just_disposition j \<and> judicial_authority j \<and> sound_reason j"

lemma right_disposition_and_authority_still_require_sound_reason:
  "\<exists>j. just_disposition j \<and> judicial_authority j \<and> \<not> admissible_judgment j"
  by (intro exI[where x="\<lparr>just_disposition = True, judicial_authority = True, sound_reason = False\<rparr>"])
     (simp add: admissible_judgment_def)

lemma slight_indications_do_not_warrant_a_definitive_condemnation:
  fixes slightOnly sufficientEvidence warrantedCondemnation :: "'c \<Rightarrow> bool"
    and doubtful :: "'c"
  assumes "slightOnly doubtful"
    "\<forall> c. slightOnly c \<longrightarrow> \<not> sufficientEvidence c"
    "\<forall> c. warrantedCondemnation c \<longrightarrow> sufficientEvidence c"
  shows "\<not> warrantedCondemnation doubtful"
  using assms by blast

lemma a_doubt_without_sufficient_cause_leaves_an_adverse_interpretation_unwarranted:
  fixes adequateCause rightlyAdverse :: "'c \<Rightarrow> bool"
    and disputed :: "'c"
  assumes "\<not> adequateCause disputed"
    "\<forall> c. rightlyAdverse c \<longrightarrow> adequateCause c"
  shows "\<not> rightlyAdverse disputed"
  using assms by blast

lemma a_written_rule_can_record_one_requirement_and_constitute_another:
  fixes groundedByEnactment recorded :: "'l \<Rightarrow> bool"
    and natural positive :: "'l"
  assumes "\<not> groundedByEnactment natural"
    "groundedByEnactment positive"
    "recorded natural \<and> recorded positive"
  shows "natural \<noteq> positive \<and> recorded natural \<and> recorded positive"
  using assms by metis

lemma a_finding_beyond_the_judges_authority_fails_the_judicial_conditions:
  assumes "\<not> judicial_authority j"
  shows "\<not> admissible_judgment j"
  using assms unfolding admissible_judgment_def by blast

end
