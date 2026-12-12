theory Perjury_And_Truth
  imports Testing_God
begin

lemma a_false_claim_cannot_attain_the_confirmatory_end_of_an_oath:
  fixes achievesConfirmation trueContent falseContent :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "falseContent oath"
    "\<forall> a. falseContent a \<longrightarrow> \<not> trueContent a"
    "\<forall> a. achievesConfirmation a \<longrightarrow> trueContent a"
  shows "\<not> achievesConfirmation oath"
  using assms by blast

lemma calling_god_to_witness_falsehood_is_irreverent_under_either_imputation:
  fixes falseInvocation imputesIgnorance imputesFalseTestimony irreverent :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "falseInvocation act"
    "\<forall> a. falseInvocation a \<longrightarrow> imputesIgnorance a \<or> imputesFalseTestimony a"
    "\<forall> a. imputesIgnorance a \<longrightarrow> irreverent a"
    "\<forall> a. imputesFalseTestimony a \<longrightarrow> irreverent a"
  shows "irreverent act"
  using assms by blast

lemma perjury_is_grave_by_its_kind_on_the_contempt_premise:
  fixes perjury includesDivineContempt graveByKind :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. perjury a \<longrightarrow> includesDivineContempt a"
    "\<forall> a. includesDivineContempt a \<longrightarrow> graveByKind a"
  shows "\<forall> a. perjury a \<longrightarrow> graveByKind a"
  using assms by blast

lemma private_inducement_differs_from_an_official_administering_anothers_request:
  fixes administers originatesDemand :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and official applicant :: "'p"
    and oath :: "'a"
  assumes "administers official oath"
    "originatesDemand applicant oath"
    "official \<noteq> applicant"
    "\<forall> p q a. originatesDemand p a \<longrightarrow> originatesDemand q a \<longrightarrow> p = q"
  shows "administers official oath \<and> \<not> originatesDemand official oath"
  using assms by blast

end
