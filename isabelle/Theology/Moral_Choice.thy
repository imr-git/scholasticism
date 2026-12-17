theory Moral_Choice
  imports Moral_Intention
begin

lemma choice_is_appetite_informed_by_reason:
  fixes chosen movesToGood orderedByJudgment appetitive rationalForm :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. chosen x \<longrightarrow> movesToGood x \<and> orderedByJudgment x"
    "\<forall> x. movesToGood x \<longrightarrow> appetitive x"
    "\<forall> x. orderedByJudgment x \<longrightarrow> rationalForm x"
    "chosen a"
  shows "appetitive a \<and> rationalForm a"
  using assms by blast

lemma determination_to_one_excludes_choice:
  fixes chooses beast :: "'p \<Rightarrow> bool"
    and available :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and b :: "'p"
  assumes "\<forall> p. chooses p \<longrightarrow> (\<exists> x y. available p x \<and> available p y \<and> x \<noteq> y)"
    "\<forall> p x y. beast p \<longrightarrow> available p x \<longrightarrow> available p y \<longrightarrow> x = y"
    "beast b"
  shows "\<not> chooses b"
  using assms by blast

lemma an_end_as_principle_is_not_chosen:
  fixes chosen conclusion presupposed :: "'r \<Rightarrow> 'g \<Rightarrow> bool"
    and practicalOrder :: "'r"
    and endGood :: "'g"
  assumes "\<forall> r g. chosen r g \<longrightarrow> conclusion r g"
    "\<forall> r g. presupposed r g \<longrightarrow> \<not> conclusion r g"
    "presupposed practicalOrder endGood"
  shows "\<not> chosen practicalOrder endGood"
  using assms by blast

lemma things_chosen_through_action:
  fixes chosen :: "'g \<Rightarrow> bool"
    and makes uses involves :: "'act \<Rightarrow> 'g \<Rightarrow> bool"
    and thing :: "'g"
  assumes "\<forall> g. chosen g \<longrightarrow> (\<exists> a. makes a g \<or> uses a g)"
    "\<forall> a g. makes a g \<longrightarrow> involves a g"
    "\<forall> a g. uses a g \<longrightarrow> involves a g"
    "chosen thing"
  shows "\<exists> a. involves a thing"
  using assms by blast

lemma choice_requires_apparent_possibility:
  fixes chosen appearsEffective appearsPossible :: "'g \<Rightarrow> bool"
    and means :: "'g"
  assumes "\<forall> g. chosen g \<longrightarrow> appearsEffective g"
    "\<forall> g. appearsEffective g \<longrightarrow> appearsPossible g"
    "\<not> appearsPossible means"
  shows "\<not> chosen means"
  using assms by blast

lemma particular_goods_leave_choice_open:
  fixes means particular seenDeficient canRefuse necessaryChoice :: "'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "\<forall> x. means x \<longrightarrow> particular x"
    "\<forall> x. particular x \<longrightarrow> seenDeficient x"
    "\<forall> x. seenDeficient x \<longrightarrow> canRefuse x"
    "\<forall> x. necessaryChoice x \<longrightarrow> \<not> canRefuse x"
    "means g"
  shows "\<not> necessaryChoice g"
  using assms by blast

end
