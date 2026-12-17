theory Faith_In_Its_Subjects
  imports Faith_As_Virtue
begin

lemma manifest_knowledge_in_one_order_leaves_room_for_an_unseen_mystery:
  fixes manifest believed :: "'c \<Rightarrow> bool"
    and familiar mystery :: "'c"
  assumes "manifest familiar"
    "believed mystery"
    "\<forall> c. believed c \<longrightarrow> \<not> manifest c"
  shows "familiar \<noteq> mystery \<and> \<not> manifest mystery"
  using assms by metis

lemma recognition_of_signs_differs_from_willing_faith:
  fixes seesSigns assents lovesTruth praisedFaith :: "'a \<Rightarrow> bool"
    and demon :: "'a"
  assumes "seesSigns demon"
    "\<forall> x. seesSigns x \<longrightarrow> assents x"
    "\<not> lovesTruth demon"
    "\<forall> x. praisedFaith x \<longrightarrow> lovesTruth x"
  shows "assents demon \<and> \<not> praisedFaith demon"
  using assms by blast

lemma obstinate_rejection_of_an_article_breaks_adherence_to_the_common_rule:
  fixes habit :: "'a \<Rightarrow> bool"
    and acknowledged :: "'c \<Rightarrow> bool"
    and prepared :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and a :: "'a"
    and p :: "'c"
  assumes "acknowledged p"
    "\<not> prepared a p"
    "\<forall> x c. habit x \<longrightarrow> acknowledged c \<longrightarrow> prepared x c"
  shows "\<not> habit a"
  using assms by blast

lemma one_ground_allows_unequal_firmness_of_participation:
  fixes ground :: "'a \<Rightarrow> 'g"
    and readiness :: "'a \<Rightarrow> 'd"
    and a b :: "'a"
  assumes "ground a = ground b"
    "readiness a \<noteq> readiness b"
  shows "\<not> (\<forall> x y. ground x = ground y \<longrightarrow> readiness x = readiness y)"
  using assms by blast

end
