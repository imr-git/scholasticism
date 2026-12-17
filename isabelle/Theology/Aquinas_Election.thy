theory Aquinas_Election
  imports Aquinas_Providence
begin

lemma direction_to_a_supernatural_end:
  fixes glory :: "'f"
    and destined naturallyAttainable directed :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and inProvidentialPlan :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. \<not> naturallyAttainable x glory)"
      "(\<forall> x f. destined x f \<longrightarrow> \<not> naturallyAttainable x f \<longrightarrow> directed x f)"
      "(\<forall> x f. directed x f \<longrightarrow> inProvidentialPlan x f)"
  shows "(\<forall> x. destined x glory \<longrightarrow> directed x glory \<and> inProvidentialPlan x glory)"
  using assms by blast

lemma the_plan_and_its_execution_in_the_recipient:
  fixes god :: "'e"
    and goalFor :: "'e \<Rightarrow> 'f"
    and belongsTo :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and predestined called glorified :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. predestined x \<longrightarrow> belongsTo (goalFor x) god)"
      "(\<forall> x. predestined x \<longrightarrow> called x)"
      "(\<forall> x. called x \<longrightarrow> predestined x \<longrightarrow> glorified x)"
  shows "(\<forall> x. predestined x \<longrightarrow> belongsTo (goalFor x) god \<and> called x \<and> glorified x)"
  using assms by blast

lemma permission_of_fault_and_penalty_for_fault:
  fixes fallsShort culpable permitted punishable :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. fallsShort x \<longrightarrow> permitted x)"
      "(\<forall> x. culpable x \<longrightarrow> punishable x)"
      "(\<exists> x. fallsShort x \<and> culpable x)"
  shows "(\<exists> x. permitted x \<and> culpable x \<and> punishable x)"
  using assms by blast

lemma predestination_presupposes_election_and_love:
  fixes predestined intendedForGlory chosen loved :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. predestined x \<longrightarrow> intendedForGlory x)"
      "(\<forall> x. intendedForGlory x \<longrightarrow> chosen x)"
      "(\<forall> x. chosen x \<longrightarrow> loved x)"
  shows "(\<forall> x. predestined x \<longrightarrow> chosen x \<and> loved x)"
  using assms by blast

lemma merit_cannot_be_an_external_ground_of_the_whole_gift:
  fixes merit gift externalGround :: "'e \<Rightarrow> bool"
  assumes "(\<forall> m. merit m \<longrightarrow> gift m)"
      "(\<forall> m. externalGround m \<longrightarrow> \<not> gift m)"
  shows "(\<forall> m. merit m \<longrightarrow> \<not> externalGround m)"
  using assms by blast

lemma infallible_order_and_free_execution:
  fixes predestined attains :: "'e \<Rightarrow> bool"
    and meansOf :: "'e \<Rightarrow> 'f"
    and chosenThrough actsFreely :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. predestined x \<longrightarrow> attains x)"
      "(\<forall> x. predestined x \<longrightarrow> chosenThrough x (meansOf x))"
      "(\<forall> x f. chosenThrough x f \<longrightarrow> actsFreely x f)"
  shows "(\<forall> x. predestined x \<longrightarrow> attains x \<and> (\<exists> f. actsFreely x f))"
  using assms by blast

lemma fixed_persons_determine_the_count:
  fixes elect included :: "'e \<Rightarrow> bool"
    and number :: "('e \<Rightarrow> bool) \<Rightarrow> nat"
  assumes "(\<forall> x. elect x \<longrightarrow> included x)"
      "(\<forall> x. included x \<longrightarrow> elect x)"
  shows "elect = included \<and> number elect = number included"
  proof -
  have same: "elect = included" using assms by (auto simp: fun_eq_iff)
  then show ?thesis by simp
qed

lemma prayer_as_a_secondary_cause_in_the_plan:
  fixes predestined attains :: "'e \<Rightarrow> bool"
    and prescribed performed :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and prayer :: "'f"
  assumes "(\<forall> x. predestined x \<longrightarrow> attains x)"
      "(\<forall> f x. prescribed f x \<longrightarrow> attains x \<longrightarrow> performed f x)"
  shows "(\<forall> x. predestined x \<longrightarrow> prescribed prayer x \<longrightarrow> attains x \<and> performed prayer x)"
  using assms by blast

lemma enrollment_as_knowledge_of_those_elected:
  fixes elected knownAsChosen inscribed :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. elected x \<longleftrightarrow> knownAsChosen x)"
      "(\<forall> x. inscribed x \<longleftrightarrow> knownAsChosen x)"
  shows "(\<forall> x. inscribed x \<longleftrightarrow> elected x)"
  using assms by blast

lemma the_office_of_the_enrolled_is_glory:
  fixes glory :: "'f"
    and inscribed :: "'e \<Rightarrow> bool"
    and principalGoal :: "'e \<Rightarrow> 'f"
    and supernatural finalGoal :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. inscribed x \<longrightarrow> supernatural (principalGoal x) \<and> finalGoal (principalGoal x))"
      "(\<forall> f. supernatural f \<longrightarrow> finalGoal f \<longrightarrow> f = glory)"
  shows "(\<forall> x. inscribed x \<longrightarrow> principalGoal x = glory)"
  using assms by blast

lemma qualified_erasure_with_an_unchanging_register:
  fixes person :: "'e"
    and early late :: "'t"
    and grace conditionalEntry :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and elected strict :: "'e \<Rightarrow> bool"
  assumes "grace person early"
      "\<not> grace person late"
      "(\<forall> x t. conditionalEntry x t \<longleftrightarrow> grace x t)"
      "(\<forall> x. strict x \<longleftrightarrow> elected x)"
  shows "conditionalEntry person early \<and> \<not> conditionalEntry person late \<and> (strict person \<longleftrightarrow> elected person)"
  using assms by blast

end
