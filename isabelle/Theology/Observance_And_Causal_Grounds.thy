theory Observance_And_Causal_Grounds
  imports Signs_And_Foreknowledge
begin

lemma the_claim_to_learn_by_looking_at_an_arbitrary_figure_lacks_both_proposed_grounds:
  fixes naturallyTeaches divinelyInstituted grounded :: "'s \<Rightarrow> bool"
    and figure :: "'s"
  assumes "\<forall> s. grounded s \<longrightarrow> naturallyTeaches s \<or> divinelyInstituted s"
    "\<not> naturallyTeaches figure"
    "\<not> divinelyInstituted figure"
  shows "\<not> grounded figure"
  using assms by blast

lemma using_a_natural_cause_for_its_proper_effect_differs_from_arbitrary_signification:
  fixes hasPower mayUseAsCause :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and remedy :: "'c"
    and effect :: "'e"
  assumes "hasPower remedy effect"
    "\<forall> c e. hasPower c e \<longrightarrow> mayUseAsCause c e"
  shows "\<exists> c. hasPower c effect \<and> mayUseAsCause c effect"
  using assms by blast

lemma a_lucky_day_claim_needs_a_ground_for_its_alleged_signification:
  fixes customary divinelyGiven dulyInstitutedOmen :: "'s \<Rightarrow> bool"
    and day :: "'s"
  assumes "customary day"
    "\<not> divinelyGiven day"
    "\<forall> s. dulyInstitutedOmen s \<longrightarrow> divinelyGiven s"
  shows "\<not> (\<forall> s. customary s \<longrightarrow> dulyInstitutedOmen s)"
  using assms by blast

lemma sacred_words_do_not_license_every_use_of_an_inscription:
  fixes containsSacredWords trustsInFastening appropriate :: "'a \<Rightarrow> bool"
    and inscription :: "'a"
  assumes "containsSacredWords inscription"
    "trustsInFastening inscription"
    "\<forall> a. trustsInFastening a \<longrightarrow> \<not> appropriate a"
  shows "\<not> (\<forall> a. containsSacredWords a \<longrightarrow> appropriate a)"
  using assms by blast

end
