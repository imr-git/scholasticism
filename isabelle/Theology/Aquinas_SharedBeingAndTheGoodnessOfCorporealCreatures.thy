theory Aquinas_SharedBeingAndTheGoodnessOfCorporealCreatures
  imports Aquinas_LombardsAuthoritiesAndTheAccountsOfMutualIndwelling
begin

lemma opposed_duration_predicates_exclude_divine_authorship_only_if_they_describe_the_same_respect_of_each_visible_thing:
  fixes body :: "'kind"
    and byGod permanent visible :: "'kind \<Rightarrow> bool"
  assumes "visible body"
    "\<forall> x. byGod x \<longrightarrow> permanent x"
    "\<forall> x. visible x \<longrightarrow> \<not> permanent x"
  shows "\<not> byGod body \<and> \<not> (\<forall> x. visible x \<longrightarrow> byGod x)"
  using assms by blast

lemma experiencing_a_creature_as_harmful_conflicts_with_the_goodness_of_creation_only_if_the_harm_makes_that_creature_bad_without_qualification:
  fixes observer :: "'person"
    and creature :: "'kind"
    and harms :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and created good :: "'kind \<Rightarrow> bool"
  assumes "harms creature observer"
    "\<forall> x p. harms x p \<longrightarrow> \<not> good x"
    "\<forall> x. created x \<longrightarrow> good x"
  shows "\<not> good creature \<and> \<not> created creature"
  using assms by blast

lemma a_visible_creatures_becoming_an_occasion_of_aversion_excludes_its_creation_by_god_only_if_a_good_source_prevents_every_bad_use:
  fixes viewer :: "'person"
    and body :: "'kind"
    and byGod :: "'kind \<Rightarrow> bool"
    and drawsAway :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "drawsAway body viewer"
    "\<forall> x. byGod x \<longrightarrow> (\<forall> p. \<not> drawsAway x p)"
  shows "\<not> byGod body \<and> (\<exists> x p. drawsAway x p)"
  using assms by blast

lemma the_makers_scope_over_heaven_earth_sea_and_their_contents_includes_a_bodily_creature_within_one_of_them:
  fixes god sea fish :: "'kind"
    and inhabits makes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and visible :: "'kind \<Rightarrow> bool"
  assumes "makes god sea"
    "inhabits fish sea \<and> visible fish"
    "\<forall> x. inhabits x sea \<longrightarrow> makes god x"
  shows "(makes god sea \<and> makes god fish) \<and> \<not> (\<forall> x. visible x \<longrightarrow> \<not> makes god x)"
  using assms by blast

lemma two_distinct_kinds_of_creature_receive_being_from_the_same_subsistent_source_under_the_participation_principle:
  fixes god body spirit :: "'kind"
    and subsists participates :: "'kind \<Rightarrow> bool"
    and receives derives :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "subsists god"
    "\<forall> x r. subsists x \<longrightarrow> \<not> receives r x"
    "\<forall> x y. subsists x \<longrightarrow> subsists y \<longrightarrow> x \<noteq> y \<longrightarrow> (\<exists> r. receives r x \<or> receives r y)"
    "\<forall> x. subsists x \<or> participates x"
    "\<forall> x. participates x \<longrightarrow> derives x god"
    "body \<noteq> god \<and> spirit \<noteq> god \<and> body \<noteq> spirit"
  shows "(participates body \<and> derives body god) \<and> (participates spirit \<and> derives spirit god) \<and> body \<noteq> spirit"
  using the_unique_subsistent_source_causes_each_participant_by_the_principle_of_received_perfection[where god=god and subsists=subsists and participates=participates and receives=receives and derives=derives, OF assms(1,2,3,4,5)] assms(6) by blast

lemma a_name_conferred_by_service_or_imitation_does_not_add_a_second_creator_of_the_world:
  fixes god rival worldly :: "'person"
    and serves callsGod creates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "serves worldly rival"
    "\<forall> p q. serves p q \<longrightarrow> callsGod p q"
    "creates god worldly"
    "\<forall> x. creates x worldly \<longrightarrow> x = god"
    "rival \<noteq> god"
  shows "(creates god worldly \<and> callsGod worldly rival \<and> \<not> creates rival worldly) \<and> \<not> (\<forall> p q. callsGod p q \<longrightarrow> creates q p)"
  using assms by blast

lemma the_identity_of_the_one_named_is_distinct_from_the_attachment_of_the_words_of_this_age_in_reading_paul:
  fixes god devil :: "'person"
    and creatorReading devilReading transposed :: "'kind"
    and subject :: "'kind \<Rightarrow> 'person"
    and qualifiesKnower :: "'kind \<Rightarrow> bool"
  assumes "subject creatorReading = god"
    "subject devilReading = devil"
    "subject transposed = god"
    "\<not> qualifiesKnower creatorReading \<and> qualifiesKnower transposed"
    "god \<noteq> devil"
  shows "(subject creatorReading = subject transposed \<and> creatorReading \<noteq> transposed) \<and> subject devilReading \<noteq> subject transposed"
  using assms by auto

lemma persistence_of_matter_is_consistent_with_the_loss_of_a_bodys_substantial_form:
  fixes matter form substance place :: "'kind"
    and endures changes :: "'kind \<Rightarrow> bool"
  assumes "endures matter \<and> changes form"
    "endures substance \<and> changes place"
    "\<forall> x. endures x \<longrightarrow> \<not> changes x"
  shows "(matter \<noteq> form \<and> substance \<noteq> place) \<and> \<not> (\<forall> x. endures x)"
  using assms by blast

lemma a_temporal_reward_can_pass_even_if_the_material_subject_of_that_reward_continues:
  fixes object glory :: "'kind"
    and rewardLasts substrateLasts :: "'kind \<Rightarrow> bool"
  assumes "\<not> rewardLasts object"
    "substrateLasts object"
    "rewardLasts glory"
  shows "(substrateLasts object \<and> \<not> rewardLasts object) \<and> object \<noteq> glory \<and> \<not> (\<forall> x. substrateLasts x \<longrightarrow> rewardLasts x)"
  using assms by blast

lemma a_limited_creature_can_benefit_one_subject_and_harm_another_without_becoming_intrinsically_evil:
  fixes patient :: "'person"
    and agent :: "'kind"
    and useful harmful :: "'kind \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and good evil :: "'kind \<Rightarrow> bool"
    and first second :: "'kind"
  assumes "good agent"
    "\<forall> x. good x \<longrightarrow> \<not> evil x"
    "useful agent patient first \<and> harmful agent patient second"
    "\<forall> a p r. useful a p r \<longrightarrow> \<not> harmful a p r"
  shows "(\<not> evil agent \<and> first \<noteq> second) \<and> \<not> (\<forall> a p r. harmful a p r \<longrightarrow> evil a)"
  using assms by blast

lemma an_unwise_use_can_turn_the_creatures_attractiveness_into_a_snare_while_that_attractiveness_still_derives_from_its_good_source:
  fixes foolish :: "'person"
    and body :: "'kind"
    and misuses diverted :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and attracts hasGood fromGod :: "'kind \<Rightarrow> bool"
  assumes "misuses foolish body"
    "\<forall> p x. misuses p x \<longrightarrow> diverted p x"
    "\<forall> p x. diverted p x \<longrightarrow> attracts x"
    "\<forall> x. attracts x \<longrightarrow> hasGood x"
    "\<forall> x. hasGood x \<longrightarrow> fromGod x"
  shows "(diverted foolish body \<and> fromGod body) \<and> \<not> (\<forall> p x. diverted p x \<longrightarrow> \<not> fromGod x)"
  using assms by blast

end
