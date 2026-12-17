theory Aquinas_TheShepherdsFreeSubjectsAndTheServiceOfCounsel
  imports Aquinas_EqualInnocenceAndTheUnequalMeasuresOfNaturalGifts
begin

lemma the_grant_over_cattle_in_augustines_reading_of_genesis_does_not_confer_ownership_of_another_rational_person:
  fixes human cattle :: "'being"
    and rational creatureOwned counseled :: "'being \<Rightarrow> bool"
  assumes "rational human \<and> \<not> rational cattle"
    "creatureOwned cattle"
    "\<forall> x. creatureOwned x \<longrightarrow> \<not> rational x"
    "counseled human"
  shows "(creatureOwned cattle \<and> \<not> creatureOwned human) \<and> (counseled human \<and> \<not> (\<forall> x. counseled x \<longrightarrow> creatureOwned x))"
  using assms by blast

lemma a_penal_subjection_first_announced_after_the_fault_cannot_account_for_every_form_of_prior_assistance:
  fixes early later :: "'period"
    and fault penalty care :: "'period \<Rightarrow> bool"
  assumes "\<not> fault early \<and> penalty later"
    "\<forall> t. penalty t \<longrightarrow> fault t"
    "care early"
  shows "\<not> penalty early \<and> fault later \<and> early \<noteq> later \<and> \<not> (\<forall> t. care t \<longrightarrow> penalty t)"
  using assms by blast

lemma the_liberty_that_excludes_servitude_remains_compatible_with_direction_which_serves_the_subjects_good:
  fixes freeSubject :: "'human"
    and free servedByCounsel enslaved :: "'human \<Rightarrow> bool"
  assumes "free freeSubject \<and> servedByCounsel freeSubject"
    "\<forall> p. free p \<longrightarrow> \<not> enslaved p"
  shows "(servedByCounsel freeSubject \<and> \<not> enslaved freeSubject) \<and> \<not> (\<forall> p. servedByCounsel p \<longrightarrow> enslaved p)"
  using assms by blast

lemma the_dominations_among_good_angels_refute_an_incompatibility_of_ordered_authority_with_unfallen_dignity:
  fixes angels :: "'community"
    and unfallen ordered :: "'community \<Rightarrow> bool"
  assumes "unfallen angels"
    "ordered angels"
  shows "(\<exists> c. unfallen c \<and> ordered c) \<and> \<not> (\<forall> c. unfallen c \<longrightarrow> \<not> ordered c)"
  using assms by blast

lemma an_authority_exercised_solely_for_the_rulers_advantage_would_frustrate_a_good_proper_to_the_subject:
  fixes original :: "'office"
    and servile appropriates distress :: "'office \<Rightarrow> bool"
  assumes "\<not> distress original"
    "\<forall> appointed. servile appointed \<longrightarrow> appropriates appointed"
    "\<forall> appointed. appropriates appointed \<longrightarrow> distress appointed"
  shows "\<not> appropriates original \<and> \<not> servile original \<and> (\<forall> appointed. servile appointed \<longrightarrow> distress appointed)"
  using assms by blast

lemma direction_to_a_common_end_requires_an_office_of_coordination_under_the_social_premise_without_making_the_members_slaves:
  fixes existsSociety :: "bool"
    and aims guides servile privateOnly :: "'office \<Rightarrow> bool"
  assumes "existsSociety"
    "existsSociety \<longrightarrow> (\<exists> appointed. guides appointed \<and> aims appointed)"
    "\<forall> appointed. aims appointed \<longrightarrow> \<not> privateOnly appointed"
    "\<forall> appointed. servile appointed \<longrightarrow> privateOnly appointed"
  shows "\<exists> appointed. guides appointed \<and> aims appointed \<and> \<not> servile appointed"
  proof -
  obtain appointed where g: "guides appointed" and a: "aims appointed" using assms(1,2) by blast
  have n: "guides appointed \<and> \<not> servile appointed" using government_for_a_common_good_need_not_be_servitude[where office=appointed and aimsAtCommonGood=aims and guidesMany=guides and servile=servile and seeksOnlyPrivateAdvantage=privateOnly, OF g a assms(3,4)] .
  show ?thesis using n a by blast
qed

lemma a_gift_entrusted_for_others_can_make_the_more_knowledgeable_person_a_servant_in_the_very_act_of_directing:
  fixes teacher learner :: "'human"
    and entrusted :: "'human \<Rightarrow> bool"
    and counsels helps serves :: "'human \<Rightarrow> 'human \<Rightarrow> bool"
  assumes "entrusted teacher"
    "\<forall> x. entrusted x \<longrightarrow> counsels x learner"
    "\<forall> x y. counsels x y \<longrightarrow> helps x y"
    "\<forall> x y. helps x y \<longrightarrow> serves x y"
  shows "(counsels teacher learner \<and> serves teacher learner) \<and> (\<exists> x. entrusted x \<and> serves x learner)"
  using assms by blast

lemma the_three_objections_together_exclude_servile_appropriation_while_an_office_caring_for_free_persons_remains:
  fixes office :: "'office"
    and freeCare common guides servile privateOnly penal :: "'office \<Rightarrow> bool"
  assumes "freeCare office \<and> \<not> penal office"
    "guides office \<and> common office"
    "\<forall> x. common x \<longrightarrow> \<not> privateOnly x"
    "\<forall> x. servile x \<longrightarrow> privateOnly x"
  shows "(freeCare office \<and> guides office \<and> \<not> servile office \<and> \<not> penal office) \<and> \<not> (\<forall> x. guides x \<longrightarrow> servile x)"
  using government_for_a_common_good_need_not_be_servitude[where office=office and aimsAtCommonGood=common and guidesMany=guides and servile=servile and seeksOnlyPrivateAdvantage=privateOnly] assms by blast

end
