theory Moral_Sorrow_Remedies
  imports Moral_Sorrow_Effects
begin

locale account =
  fixes pleasant repose relieves_sorrow :: "'occasion \<Rightarrow> bool"
  assumes rest_in_good: "\<And>x. pleasant x \<Longrightarrow> repose x"
    and rest_against_fatigue: "\<And>x. repose x \<Longrightarrow> relieves_sorrow x"
begin

lemma pleasure_as_rest: "pleasant x \<Longrightarrow> relieves_sorrow x"
  using rest_in_good rest_against_fatigue by blast

lemma weeping_fits_the_disposition:
  assumes "expressesGrief x"
    "\<forall>a. expressesGrief a \<longrightarrow> fitting a"
    "\<forall>a. fitting a \<longrightarrow> pleasant a"
  shows "relieves_sorrow x"
  using assms pleasure_as_rest by blast

lemma friends_grief_signifies_love:
  assumes "friendCondoles x"
    "\<forall>a. friendCondoles a \<longrightarrow> perceivesLove a"
    "\<forall>a. perceivesLove a \<longrightarrow> pleasant a"
  shows "relieves_sorrow x"
  using assms pleasure_as_rest by blast

lemma contemplation_supports_joy:
  assumes "contemplates x"
    "lovesTruth x"
    "\<forall>a. contemplates a \<longrightarrow> lovesTruth a \<longrightarrow> pleasant a"
  shows "relieves_sorrow x"
  using assms pleasure_as_rest by blast

lemma restoration_and_pleasure:
  assumes "restores x"
    "perceived x"
    "\<forall>a. restores a \<longrightarrow> perceived a \<longrightarrow> pleasant a"
  shows "relieves_sorrow x"
  using assms pleasure_as_rest by blast

end

end
