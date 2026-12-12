theory One_Act_And_Two_Orders_Of_Classification
  imports Moral_Goodness
begin

lemma an_act_can_belong_to_two_moral_kinds_neither_of_which_contains_the_other:
  fixes combined otherTheft otherPursuit :: "'act"
    and theft adulterousAim :: "'act \<Rightarrow> bool"
  assumes both: "theft combined \<and> adulterousAim combined"
    and onlyTheft: "theft otherTheft \<and> \<not> adulterousAim otherTheft"
    and onlyPursuit: "adulterousAim otherPursuit \<and> \<not> theft otherPursuit"
  shows "((\<exists> a. theft a \<and> adulterousAim a)) \<and> \<not> ((\<forall> a. theft a \<longrightarrow> adulterousAim a)) \<and> \<not> ((\<forall> a. adulterousAim a \<longrightarrow> theft a))"
proof -
  have first: "(\<exists>a. theft a \<and> adulterousAim a) \<and> \<not> (\<forall>a. theft a \<longrightarrow> adulterousAim a)"
    by (rule accidentally_conjoined_species_can_diverge[where theft=theft and adulterousPurpose=adulterousAim and both=combined and other=otherTheft, OF both onlyTheft])
  show ?thesis using first onlyPursuit by blast
qed

lemma a_fixed_exterior_description_need_not_bound_the_further_purposes:
  "\<exists>(exterior :: nat \<Rightarrow> unit) (purpose :: nat \<Rightarrow> nat).
    (\<forall>i. exterior i = ()) \<and> (\<forall>b. \<exists>i. exterior i = () \<and> b < purpose i)"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>i. i"]) (auto intro: lessI)

lemma the_determination_by_a_particular_means_falls_under_its_per_se_end:
  fixes specificWork directedToCommonGoal :: "'act \<Rightarrow> bool"
    and another :: "'act"
  assumes perSe: "(\<forall> a. specificWork a \<longrightarrow> directedToCommonGoal a)"
    and differentMeans: "directedToCommonGoal another \<and> \<not> specificWork another"
  shows "((\<forall> a. specificWork a \<longrightarrow> directedToCommonGoal a)) \<and> \<not> ((\<forall> a. directedToCommonGoal a \<longrightarrow> specificWork a))"
using assms by blast

lemma a_valid_subdivision_determines_the_difference_already_introduced:
  fixes twoFooted footed secondDivision priorDifference :: "'subject \<Rightarrow> bool"
    and counterexample :: "'subject"
  assumes determines: "(\<forall> x. twoFooted x \<longrightarrow> footed x)"
    and unrelated: "secondDivision counterexample \<and> \<not> priorDifference counterexample"
  shows "((\<forall> x. twoFooted x \<longrightarrow> footed x)) \<and> \<not> ((\<forall> x. secondDivision x \<longrightarrow> priorDifference x))"
using assms by blast

lemma what_is_last_in_execution_can_be_prior_in_the_order_of_intention:
  fixes goal means :: "'term"
    and earlierInExecution earlierInIntention :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
  assumes performance: "earlierInExecution means goal"
    and deliberation: "earlierInintention goal means"
    and strict: "(\<forall> x y. earlierInintention x y \<longrightarrow> \<not> earlierInintention y x)"
  shows "\<not> ((\<forall> x y. earlierInExecution x y \<longrightarrow> earlierInintention x y))"
using assms by blast

lemma a_more_general_part_of_a_definition_can_be_formal_without_being_more_specific:
  fixes genus species :: "'subject \<Rightarrow> bool"
    and member outside :: "'subject"
  assumes inSpecies: "species member"
    and essential: "(\<forall> x. species x \<longrightarrow> genus x)"
    and lessRestricted: "genus outside \<and> \<not> species outside"
  shows "(species member \<and> genus member) \<and> \<not> ((\<forall> x. genus x \<longrightarrow> species x))"
using assms by blast

end
