theory Moral_Original_Disorder
  imports Moral_Original_Transmission
begin

lemma lost_harmony_constitutes_a_disposition_in_the_broad_sense:
  fixes settledDisorder stableDisposition broadHabit :: "'d \<Rightarrow> bool"
    and d :: "'d"
  assumes "settledDisorder d"
    "\<forall> x. settledDisorder x \<longrightarrow> stableDisposition x"
    "\<forall> x. stableDisposition x \<longrightarrow> broadHabit x"
  shows "broadHabit d"
  using assms by blast

datatype 'p privation_instance = PrivationOf 'p

lemma common_type_distinct_instances:
  assumes "a \<noteq> b"
  shows "PrivationOf a \<noteq> PrivationOf b"
  using assms by simp

lemma formal_privation_and_material_concupiscence_differ_in_role:
  fixes lacksJustice powersDisordered seeksChangeable formalDefect materialConcupiscence :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "lacksJustice a"
    "\<forall> x. lacksJustice x \<longrightarrow> powersDisordered x"
    "\<forall> x. powersDisordered x \<longrightarrow> seeksChangeable x"
    "\<forall> x. lacksJustice x \<longrightarrow> formalDefect x"
    "\<forall> x. seeksChangeable x \<longrightarrow> materialConcupiscence x"
  shows "formalDefect a \<and> materialConcupiscence a"
  using assms by blast

lemma a_whole_privation_gives_no_unequal_remainders:
  fixes remaining :: "'a \<Rightarrow> 'g"
    and noneLeft :: "'g"
    and whollyDeprived :: "'a \<Rightarrow> bool"
    and a b :: "'a"
  assumes "whollyDeprived a"
    "whollyDeprived b"
    "\<forall> x. whollyDeprived x \<longrightarrow> remaining x = noneLeft"
  shows "remaining a = remaining b"
  using assms by metis

end
