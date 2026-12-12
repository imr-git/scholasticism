theory Justice_And_Judicial_Office
  imports Justice_And_Possession
begin

lemma a_commission_or_an_ordinary_office_must_reach_the_person_judged:
  fixes ordinary commissioned bindingJudgment :: "'p \<Rightarrow> bool"
    and judge :: "'p"
  assumes "\<not> ordinary judge"
    "\<not> commissioned judge"
    "\<forall> p. bindingJudgment p \<longrightarrow> ordinary p \<or> commissioned p"
  shows "\<not> bindingJudgment judge"
  using assms by blast

lemma private_knowledge_and_evidence_available_to_a_public_office_can_differ:
  fixes personallyKnown establishedOnRecord :: "'f \<Rightarrow> bool"
    and fact :: "'f"
  assumes "personallyKnown fact"
    "\<not> establishedOnRecord fact"
  shows "\<not> (\<forall> f. personallyKnown f \<longrightarrow> establishedOnRecord f)"
  using assms by blast

lemma the_offices_of_accusation_and_judgment_have_distinct_functions:
  fixes accuses decides :: "'p \<Rightarrow> bool"
    and claimant adjudicator :: "'p"
  assumes "accuses claimant"
    "decides adjudicator"
    "\<not> accuses adjudicator"
  shows "claimant \<noteq> adjudicator \<and> decides adjudicator"
  using assms by metis

lemma forgiving_a_private_injury_does_not_alone_settle_the_public_office:
  fixes privateClaimReleased competentToRelease lawfulRelease :: "'c \<Rightarrow> bool"
    and matter :: "'c"
  assumes "privateClaimReleased matter"
    "\<not> competentToRelease matter"
    "\<forall> c. lawfulRelease c \<longrightarrow> competentToRelease c"
  shows "privateClaimReleased matter \<and> \<not> lawfulRelease matter"
  using assms by blast

end
