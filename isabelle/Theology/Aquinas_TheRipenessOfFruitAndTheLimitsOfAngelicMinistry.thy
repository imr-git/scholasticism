theory Aquinas_TheRipenessOfFruitAndTheLimitsOfAngelicMinistry
  imports Aquinas_TheWhitenessOfAThingAndTheComingToBeOfASubsistentSoul
begin

lemma the_suns_action_on_a_receiving_body_does_not_make_causal_mediation_uniform_across_every_order:
  fixes growth origination :: "'process"
    and ordered needsSubject :: "'process \<Rightarrow> bool"
  assumes "ordered growth \<and> ordered origination"
    "needsSubject growth \<and> \<not> needsSubject origination"
  shows "(ordered growth \<and> needsSubject growth) \<and> (ordered origination \<and> \<not> needsSubject origination) \<and> \<not> (\<forall> x. ordered x \<longrightarrow> needsSubject x)"
  using assms by blast

lemma the_good_can_be_the_same_origin_and_end_while_the_messenger_leading_a_soul_to_it_has_no_part_in_giving_that_soul_its_being:
  fixes angel god :: "'agent"
    and soul :: "'soul"
    and directsTo :: "'agent \<Rightarrow> 'soul \<Rightarrow> 'agent \<Rightarrow> bool"
    and givesBeing :: "'agent \<Rightarrow> 'soul \<Rightarrow> bool"
  assumes "directsTo angel soul god"
    "givesBeing god soul"
    "\<forall> x. givesBeing x soul \<longrightarrow> x = god"
    "angel \<noteq> god"
  shows "(directsTo angel soul god \<and> \<not> givesBeing angel soul) \<and> givesBeing god soul \<and> \<not> (\<forall> x. directsTo x soul god \<longrightarrow> givesBeing x soul)"
  using assms by blast

lemma the_mature_fruits_power_to_reproduce_its_own_kind_does_not_make_rank_sufficient_for_creating_an_inferior_kind:
  fixes fruit angel humanSoul :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and reproduces creates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "reproduces fruit fruit"
    "rank humanSoul < rank angel"
    "\<not> creates angel humanSoul"
  shows "reproduces fruit fruit \<and> angel \<noteq> humanSoul \<and> \<not> (\<forall> x y. rank y < rank x \<longrightarrow> creates x y)"
  using assms by (metis less_irrefl)

lemma the_breath_clause_names_god_as_giver_of_life_while_excluding_a_created_maker_requires_an_additional_causal_premise:
  fixes god angel :: "'agent"
    and named givesLife creates :: "'agent \<Rightarrow> bool"
  assumes "named god \<and> givesLife god"
    "angel \<noteq> god"
    "\<forall> x. givesLife x \<longrightarrow> creates x"
    "\<forall> x. creates x \<longrightarrow> x = god"
  shows "(named god \<and> creates god) \<and> \<not> givesLife angel \<and> (\<forall> x. givesLife x \<longrightarrow> x = god)"
  using assms by blast

lemma a_secondary_agent_that_needs_a_prior_subject_cannot_be_the_creative_instrument_of_the_souls_origin:
  fixes god angel :: "'agent"
    and creates principal instrumental :: "'agent \<Rightarrow> bool"
    and usesSubject :: "'agent \<Rightarrow> 'matter \<Rightarrow> bool"
  assumes "\<forall> x. creates x \<longrightarrow> principal x \<or> instrumental x"
    "\<forall> x. principal x \<longrightarrow> creates x \<longrightarrow> x = god"
    "\<forall> x. instrumental x \<longrightarrow> (\<exists> m. usesSubject x m)"
    "\<forall> x m. creates x \<longrightarrow> \<not> usesSubject x m"
    "angel \<noteq> god"
  shows "(\<forall> x. creates x \<longrightarrow> x = god) \<and> \<not> creates angel"
  using creation_excludes_an_independently_creating_instrument[where god=god and creates=creates and principal=principal and instrumental=instrumental and usesSubstrate=usesSubject, OF assms(1-4)] assms(5) by blast

lemma the_actual_production_of_the_soul_and_the_exclusion_of_every_other_creator_jointly_identify_its_immediate_cause:
  fixes god angel :: "'agent"
    and soul :: "'soul"
    and produces creates :: "'agent \<Rightarrow> 'soul \<Rightarrow> bool"
  assumes "\<exists> x. produces x soul"
    "\<forall> x. produces x soul \<longrightarrow> creates x soul"
    "\<forall> x y. creates x y \<longrightarrow> x = god"
    "angel \<noteq> god"
  shows "(produces god soul \<and> creates god soul) \<and> \<not> produces angel soul"
  using the_soul_has_no_created_maker_as_intermediate_creator[where god=god and soul=soul and produces=produces and creates=creates, OF assms(1-3)] assms(2,4) by blast

lemma the_single_reply_classifies_producing_a_peer_producing_a_lesser_body_and_guiding_an_inferior_as_subject_presupposing_actions:
  fixes peer lower guidance creation :: "'act"
    and changes needsSubject :: "'act \<Rightarrow> bool"
  assumes "changes peer \<and> changes lower \<and> changes guidance"
    "\<forall> x. changes x \<longrightarrow> needsSubject x"
    "\<not> needsSubject creation"
  shows "(needsSubject peer \<and> needsSubject lower \<and> needsSubject guidance) \<and> (creation \<noteq> peer \<and> creation \<noteq> lower \<and> creation \<noteq> guidance)"
  using assms by blast

end
