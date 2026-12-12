theory Moral_Delight_Causes
  imports Moral_Delight
begin

lemma pleasure_presupposes_an_operation:
  fixes delights knowsAttained :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and knowsThrough :: "'p \<Rightarrow> 'g \<Rightarrow> 'a \<Rightarrow> bool"
    and p :: "'p"
    and g :: "'g"
  assumes "delights p g"
    "\<forall> x y. delights x y \<longrightarrow> knowsAttained x y"
    "\<forall> x y. knowsAttained x y \<longrightarrow> (\<exists> a. knowsThrough x y a)"
  shows "\<exists> a. knowsThrough p g a"
  using assms by blast

lemma change_can_restore_due_measure:
  fixes excess removalRestores welcomesRemoval :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and p :: "'p"
    and source :: "'g"
  assumes "excess p source"
    "\<forall> x y. excess x y \<longrightarrow> removalRestores x y"
    "\<forall> x y. removalRestores x y \<longrightarrow> welcomesRemoval x y"
  shows "welcomesRemoval p source"
  using assms by blast

lemma present_possession_hope_and_memory:
  fixes closer yieldsGreaterDelight :: "'mode \<Rightarrow> 'mode \<Rightarrow> bool"
    and actual hopeful remembered :: "'mode"
  assumes "closer actual hopeful"
    "closer hopeful remembered"
    "\<forall> x y. closer x y \<longrightarrow> yieldsGreaterDelight x y"
    "\<forall> x y z. closer x y \<longrightarrow> closer y z \<longrightarrow> closer x z"
  shows "yieldsGreaterDelight actual hopeful \<and> yieldsGreaterDelight hopeful remembered \<and> yieldsGreaterDelight actual remembered"
  using assms by blast

lemma remembered_sorrow_can_cause_present_delight:
  fixes remembers escaped awareOfSafety rejoices :: "'e \<Rightarrow> bool"
    and e :: "'e"
  assumes "remembers e"
    "escaped e"
    "\<forall> x. remembers x \<longrightarrow> escaped x \<longrightarrow> awareOfSafety x"
    "\<forall> x. awareOfSafety x \<longrightarrow> rejoices x"
  shows "rejoices e"
  using assms by blast

lemma praise_can_give_pleasure_through_appraisal:
  fixes praises :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and credible :: "'p \<Rightarrow> bool"
    and awareOfGood delights :: "'p \<Rightarrow> bool"
    and speaker hearer :: "'p"
  assumes "praises speaker hearer"
    "credible speaker"
    "\<forall> x y. credible x \<longrightarrow> praises x y \<longrightarrow> awareOfGood y"
    "\<forall> x. awareOfGood x \<longrightarrow> delights x"
  shows "delights hearer"
  using assms by blast

lemma beneficence_toward_a_friend_can_delight:
  fixes givesGood :: "'p \<Rightarrow> 'p \<Rightarrow> 'g \<Rightarrow> bool"
    and friend :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and treatsAsOwn delightsIn :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and giver recipient :: "'p"
    and gift :: "'g"
  assumes "friend giver recipient"
    "givesGood giver recipient gift"
    "\<forall> x y g. friend x y \<longrightarrow> givesGood x y g \<longrightarrow> treatsAsOwn x g"
    "\<forall> x g. treatsAsOwn x g \<longrightarrow> delightsIn x g"
  shows "delightsIn giver gift"
  using assms by blast

lemma likeness_and_competition:
  fixes like competes agreeableAsLike obstructs unwelcomeAsRival :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and p q :: "'p"
  assumes "like p q"
    "competes p q"
    "\<forall> x y. like x y \<longrightarrow> agreeableAsLike x y"
    "\<forall> x y. competes x y \<longrightarrow> obstructs x y"
    "\<forall> x y. obstructs x y \<longrightarrow> unwelcomeAsRival x y"
  shows "agreeableAsLike p q \<and> unwelcomeAsRival p q"
  using assms by blast

lemma wonder_pleases_through_hope_of_understanding:
  fixes seesEffect knowsCause inquires hopes delights :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "seesEffect p"
    "\<not> knowsCause p"
    "\<forall> x. seesEffect x \<longrightarrow> \<not> knowsCause x \<longrightarrow> inquires x"
    "hopes p"
    "\<forall> x. inquires x \<longrightarrow> hopes x \<longrightarrow> delights x"
  shows "delights p"
  using assms by blast

end
