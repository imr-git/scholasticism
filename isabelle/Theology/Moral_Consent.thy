theory Moral_Consent
  imports Moral_Counsel
begin

lemma consent_as_appetitive_adherence:
  fixes consent appetitive :: "'a \<Rightarrow> bool"
    and adheres approves :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> a. consent a \<longrightarrow> (\<exists> g. adheres a g \<and> approves a g)"
    "\<forall> a g. adheres a g \<longrightarrow> approves a g \<longrightarrow> appetitive a"
    "consent act"
  shows "\<exists> g. adheres act g \<and> appetitive act"
  using assms by blast

lemma instinctive_appetite_is_not_consent:
  fixes beast appetites applies controls consents :: "'p \<Rightarrow> bool"
    and b :: "'p"
  assumes "beast b"
    "\<forall> x. beast x \<longrightarrow> appetites x \<and> \<not> controls x"
    "\<forall> x. consents x \<longrightarrow> applies x"
    "\<forall> x. applies x \<longrightarrow> controls x"
  shows "appetites b \<and> \<not> consents b"
  using assms by blast

lemma consent_follows_counsel_about_means:
  fixes consented determinedByCounsel means ultimate :: "'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "\<forall> x. consented x \<longrightarrow> determinedByCounsel x"
    "\<forall> x. determinedByCounsel x \<longrightarrow> means x"
    "\<forall> x. ultimate x \<longrightarrow> \<not> means x"
    "ultimate g"
  shows "\<not> consented g"
  using assms by blast

lemma final_consent_requires_higher_reason:
  fixes finalConsent finalVerdict divineReviewOpen :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "\<forall> x. finalConsent x \<longrightarrow> finalVerdict x"
    "\<forall> x. divineReviewOpen x \<longrightarrow> \<not> finalVerdict x"
    "divineReviewOpen a"
  shows "\<not> finalConsent a"
  using assms by blast

end
