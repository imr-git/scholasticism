theory Moral_Counsel
  imports Moral_Choice
begin

lemma uncertainty_calls_for_inquiry:
  fixes chosen judged uncertain investigated :: "'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "\<forall> x. chosen x \<longrightarrow> judged x"
    "\<forall> x. judged x \<longrightarrow> uncertain x \<longrightarrow> investigated x"
    "uncertain g"
    "chosen g"
  shows "investigated g"
  using assms by blast

lemma counsel_is_relative_to_an_end:
  fixes assumesEnd considersMeans queries :: "'r \<Rightarrow> 'g \<Rightarrow> bool"
    and medical higher :: "'r"
    and health :: "'g"
  assumes "assumesEnd medical health"
    "considersMeans higher health"
    "\<forall> r g. assumesEnd r g \<longrightarrow> \<not> queries r g"
    "\<forall> r g. considersMeans r g \<longrightarrow> queries r g"
  shows "\<not> queries medical health \<and> queries higher health \<and> medical \<noteq> higher"
  using assms by metis

lemma counsel_collects_overlooked_circumstances:
  fixes notices :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and inCouncil :: "'p \<Rightarrow> bool"
    and first second :: "'p"
    and c :: "'c"
  assumes "inCouncil second"
    "notices second c"
    "\<not> notices first c"
  shows "(\<exists> p. inCouncil p \<and> notices p c) \<and> first \<noteq> second"
  using assms by metis

lemma settled_or_negligible_matters_need_no_counsel:
  fixes settled negligible doubtful debated :: "'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "\<forall> x. debated x \<longrightarrow> doubtful x"
    "\<forall> x. settled x \<longrightarrow> \<not> doubtful x"
    "\<forall> x. negligible x \<longrightarrow> \<not> doubtful x"
    "settled g \<or> negligible g"
  shows "\<not> debated g"
  using assms by blast

lemma counsel_resolves_from_end_to_means:
  fixes requiredFor earlierInExecution priorInInquiry :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and first middle endGood :: "'g"
  assumes "requiredFor first middle"
    "requiredFor middle endGood"
    "\<forall> x y. requiredFor x y \<longrightarrow> earlierInExecution x y"
    "\<forall> x y. requiredFor x y \<longrightarrow> priorInInquiry y x"
  shows "(earlierInExecution first middle \<and> earlierInExecution middle endGood) \<and> (priorInInquiry endGood middle \<and> priorInInquiry middle first)"
  using assms by blast

lemma counsel_stops_at_the_first_doable_act:
  fixes immediatelyDoable finalConclusion firstExecutable :: "'g \<Rightarrow> bool"
    and inquiryReaches :: "'g \<Rightarrow> bool"
  assumes "\<exists> x. inquiryReaches x \<and> immediatelyDoable x"
    "\<forall> x. inquiryReaches x \<longrightarrow> immediatelyDoable x \<longrightarrow> finalConclusion x"
    "\<forall> x. finalConclusion x \<longrightarrow> immediatelyDoable x \<longrightarrow> firstExecutable x"
  shows "\<exists> x. finalConclusion x \<and> firstExecutable x"
  using assms by blast

end
