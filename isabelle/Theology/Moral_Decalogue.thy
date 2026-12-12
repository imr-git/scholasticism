theory Moral_Decalogue
  imports Moral_Old_Precepts
begin

lemma naturally_grounded_moral_judgment_can_require_teaching:
  fixes rationalGood naturalPrecept needsTeaching immediatelyObvious :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "rationalGood p"
    "\<forall> x. rationalGood x \<longrightarrow> naturalPrecept x"
    "needsTeaching p"
    "\<forall> x. needsTeaching x \<longrightarrow> \<not> immediatelyObvious x"
  shows "naturalPrecept p \<and> \<not> immediatelyObvious p"
  using assms by blast

lemma precept_and_counsel_follow_different_degrees_of_necessity:
  fixes necessaryForOrder furtherPerfection commanded counseled :: "'a \<Rightarrow> bool"
    and x y :: "'a"
  assumes "necessaryForOrder x"
    "furtherPerfection y"
    "\<forall> a. necessaryForOrder a \<longrightarrow> commanded a"
    "\<forall> a. furtherPerfection a \<longrightarrow> counseled a"
  shows "commanded x \<and> counseled y"
  using assms by blast

lemma the_decalogue_mediates_two_orders_of_inference:
  fixes entails :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first command conclusion :: "'p"
  assumes "entails first command"
    "entails command conclusion"
    "\<forall> x y z. entails x y \<longrightarrow> entails y z \<longrightarrow> entails x z"
  shows "entails first conclusion"
  using assms by blast

datatype decalogue_command = OneGod | DivineName | Sabbath | Parents | Life | Marriage |
  Property | Testimony | CovetSpouse | CovetGoods
definition first_table :: "decalogue_command list" where
  "first_table = [OneGod, DivineName, Sabbath]"
definition second_table :: "decalogue_command list" where
  "second_table = [Parents, Life, Marriage, Property, Testimony, CovetSpouse, CovetGoods]"

lemma augustinian_numbering_covers_ten:
  "length first_table = 3 \<and> length second_table = 7 \<and>
   (\<forall>c. c \<in> set (first_table @ second_table))"
proof -
  have all: "\<And>c. c \<in> set (first_table @ second_table)"
    by (case_tac c; simp add: first_table_def second_table_def)
  show ?thesis using all by (simp add: first_table_def second_table_def)
qed

lemma the_first_table_orders_three_forms_of_reverence:
  fixes honorsUnity honorsTruth restsInGood directsToGod :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "honorsUnity a \<and> honorsTruth a \<and> restsInGood a"
    "\<forall> x. honorsUnity x \<longrightarrow> honorsTruth x \<longrightarrow> restsInGood x \<longrightarrow> directsToGod x"
  shows "directsToGod a"
  using assms by blast

lemma priority_of_benefaction_explains_the_place_of_parents:
  fixes greaterBenefaction greaterDebt earlier :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and parents other :: "'r"
  assumes "greaterBenefaction parents other"
    "\<forall> x y. greaterBenefaction x y \<longrightarrow> greaterDebt x y"
    "\<forall> x y. greaterDebt x y \<longrightarrow> earlier x y"
  shows "earlier parents other"
  using assms by blast

lemma sapiential_order_grounds_the_mode_of_promulgation:
  fixes fromDivineWisdom wiselyOrdered dueMode :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "fromDivineWisdom p"
    "\<forall> x. fromDivineWisdom x \<longrightarrow> wiselyOrdered x"
    "\<forall> x. wiselyOrdered x \<longrightarrow> dueMode x"
  shows "dueMode p"
  using assms by blast

lemma dispensation_cannot_set_aside_the_order_of_justice_as_such:
  fixes contradictsJustice servesJustice legitimateDispensation :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "contradictsJustice a"
    "\<forall> x. contradictsJustice x \<longrightarrow> \<not> servesJustice x"
    "\<forall> x. legitimateDispensation x \<longrightarrow> servesJustice x"
  shows "\<not> legitimateDispensation a"
  using assms by blast

lemma performance_of_a_duty_can_precede_a_rooted_habit:
  fixes honorsParents meetsDeed hasRootedPiety :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "honorsParents a"
    "\<forall> x. honorsParents x \<longrightarrow> meetsDeed x"
    "\<not> hasRootedPiety a"
  shows "\<exists> x. meetsDeed x \<and> \<not> hasRootedPiety x"
  using assms by blast

lemma the_precept_of_charity_differs_from_a_particular_duty:
  fixes honors meetsHonor hasCharity meetsCharity :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "honors a"
    "\<forall> x. honors x \<longrightarrow> meetsHonor x"
    "\<not> hasCharity a"
    "\<forall> x. meetsCharity x \<longrightarrow> hasCharity x"
  shows "meetsHonor a \<and> \<not> meetsCharity a"
  using assms by blast

lemma a_further_moral_precept_can_specify_false_witness:
  fixes falseJudgment bearsFalseWitness prohibited :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "falseJudgment a"
    "\<forall> x. falseJudgment x \<longrightarrow> bearsFalseWitness x"
    "\<forall> x. bearsFalseWitness x \<longrightarrow> prohibited x"
  shows "prohibited a"
  using assms by blast

lemma doing_what_is_just_differs_from_being_made_just:
  fixes prescribesDue directsJustice confersGrace justifiesEfficiently :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "prescribesDue p"
    "\<forall> x. prescribesDue x \<longrightarrow> directsJustice x"
    "\<not> confersGrace p"
    "\<forall> x. justifiesEfficiently x \<longrightarrow> confersGrace x"
  shows "directsJustice p \<and> \<not> justifiesEfficiently p"
  using assms by blast

end
