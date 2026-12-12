theory Aquinas_AngelicAndBodilyOriginsAndTheLimitsOfDoctrinalAgreement
  imports Aquinas_TheBeginningOfAnIntellectualLifeAndItsEndurance
begin

lemma the_ages_of_service_in_jeromes_commentary_cannot_be_counted_by_the_terrestrial_cycles_they_are_supposed_to_precede:
  fixes service firstCycle :: "'kind"
    and prior :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and inCycles serves :: "'kind \<Rightarrow> bool"
  assumes "prior service firstCycle"
    "serves service"
    "\<forall> t. inCycles t \<longrightarrow> \<not> prior t firstCycle"
    "inCycles firstCycle"
  shows "(serves service \<and> \<not> inCycles service) \<and> service \<noteq> firstCycle \<and> \<not> (\<forall> s. serves s \<longrightarrow> inCycles s)"
  using the_ages_proposed_by_readers_of_jerome_would_have_to_extend_beyond_the_cycles_of_the_world[where service=service and worldBeginning=firstCycle and prior=prior and inWorldTime=inCycles and angelsServe=serves] assms by blast

lemma gregorys_two_creations_are_ordered_once_the_divine_conception_is_taken_as_its_accomplished_work:
  fixes heavenly visible :: "'kind"
    and conception work :: "'kind \<Rightarrow> nat"
  assumes "conception heavenly < conception visible"
    "work heavenly = conception heavenly \<and> work visible = conception visible"
  shows "work heavenly < work visible \<and> heavenly \<noteq> visible"
  using assms by force

lemma intermediate_rank_implies_an_intermediate_time_only_if_the_order_of_natures_is_preserved_by_the_proposed_temporal_scale:
  fixes angel matter :: "'person"
    and rank :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and starts :: "'person \<Rightarrow> nat"
  assumes "rank angel matter"
    "starts angel = starts matter"
  shows "(rank angel matter \<and> \<not> starts angel < starts matter) \<and> \<not> (\<forall> x y. rank x y \<longrightarrow> starts x < starts y)"
  using priority_in_dignity_need_not_be_priority_in_time[where angel=angel and matter=matter and beginsAt=starts and nobler=rank] assms by blast

lemma an_increase_in_ontological_distance_does_not_by_itself_give_a_direction_to_the_interval_between_creations:
  fixes angel matter formed :: "'kind"
    and starts :: "'kind \<Rightarrow> nat"
    and moreDistant :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "starts matter < starts formed"
    "starts angel = starts matter"
    "moreDistant angel formed"
  shows "(starts angel < starts formed \<and> \<not> starts angel < starts matter) \<and> \<not> (\<forall> k. moreDistant k formed \<longrightarrow> starts k < starts matter)"
  using assms by force

lemma the_creation_in_genesis_is_prior_to_every_created_thing_only_on_the_unrestricted_reading_of_the_beginning:
  fixes angel matter :: "'person"
    and created :: "'person \<Rightarrow> bool"
    and prior :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "created angel"
    "\<forall> x. created x \<longrightarrow> \<not> prior x matter"
  shows "\<not> prior angel matter \<and> \<not> (\<exists> x. created x \<and> prior x matter)"
  using assms by blast

lemma a_complete_first_order_with_bodily_and_spiritual_parts_gives_them_a_common_origin_on_the_stated_hypothesis_of_perfection:
  fixes angel body :: "'person"
    and part :: "'person \<Rightarrow> bool"
    and begins :: "'person \<Rightarrow> nat"
    and first :: "nat"
  assumes "part angel \<and> part body"
    "\<forall> x. part x \<longrightarrow> begins x = first"
  shows "begins angel = begins body \<and> (\<not> begins angel < begins body \<and> \<not> begins body < begins angel)"
  using co_creation_on_the_hypothesis_of_an_integral_whole[where angelic=angel and bodily=body and createdAt=begins and partOfWorld=part and first=first] assms by force

lemma a_preference_for_simultaneous_creation_while_gregorys_alternative_is_permissible_does_not_make_every_unchosen_account_a_doctrinal_error:
  fixes commonOrigin earlierAngels :: "'kind"
    and weight :: "'kind \<Rightarrow> nat"
    and withinFaith :: "'kind \<Rightarrow> bool"
  assumes "weight earlierAngels < weight commonOrigin"
    "withinFaith earlierAngels"
  shows "commonOrigin \<noteq> earlierAngels \<and> \<not> (\<forall> proposal. weight proposal < weight commonOrigin \<longrightarrow> \<not> withinFaith proposal)"
  using assms by force

lemma agreement_with_gregory_on_the_confession_about_the_creator_leaves_open_disagreement_on_the_relative_date_of_two_creations:
  fixes gregory thomas :: "'person"
    and firstCreation :: "'kind"
    and confesses :: "'person \<Rightarrow> bool"
    and chronology :: "'person \<Rightarrow> 'kind"
  assumes "confesses gregory \<and> confesses thomas"
    "chronology gregory = firstCreation"
    "chronology thomas \<noteq> firstCreation"
  shows "(confesses gregory \<and> confesses thomas \<and> chronology gregory \<noteq> chronology thomas) \<and> \<not> (\<forall> x y. confesses x \<longrightarrow> confesses y \<longrightarrow> chronology x = chronology y)"
  using assms by metis

lemma agreement_on_angels_preceding_human_beings_leaves_room_for_disagreement_over_the_first_heaven:
  fixes gregory others :: "'kind"
    and angel heaven human :: "'kind \<Rightarrow> nat"
  assumes "angel gregory < heaven gregory"
    "heaven others < angel others"
    "angel gregory < human gregory \<and> angel others < human others"
  shows "(angel gregory < human gregory \<and> angel others < human others) \<and> gregory \<noteq> others \<and> \<not> (\<forall> reading. angel reading < human reading \<longrightarrow> angel reading < heaven reading)"
  using assms by force

lemma gods_priority_as_the_source_of_an_order_cannot_be_transferred_to_a_member_merely_because_the_member_is_nobler_than_others:
  fixes god angel body :: "'person"
    and part aboveWhole :: "'person \<Rightarrow> bool"
    and nobler :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "aboveWhole god"
    "part angel"
    "nobler angel body"
    "\<forall> x. aboveWhole x \<longrightarrow> \<not> part x"
  shows "god \<noteq> angel \<and> \<not> aboveWhole angel \<and> \<not> (\<forall> x y. nobler x y \<longrightarrow> aboveWhole x)"
  using assms by metis

lemma the_common_matter_of_bodies_gives_a_sense_in_which_their_origin_is_together_that_the_creation_of_an_angel_alone_cannot_supply:
  fixes spiritOnly materialBeginning :: "'kind"
    and matterExists exampleInMatter complete :: "'kind \<Rightarrow> bool"
  assumes "\<not> matterExists spiritOnly"
    "matterExists materialBeginning"
    "\<forall> s. complete s \<longrightarrow> matterExists s"
    "\<forall> s. matterExists s \<longrightarrow> exampleInMatter s"
  shows "(exampleInMatter materialBeginning \<and> \<not> complete spiritOnly) \<and> materialBeginning \<noteq> spiritOnly"
  using assms by metis

lemma if_an_angel_precedes_the_first_body_genesis_can_still_state_the_first_bodily_beginning_but_no_longer_the_first_creature_without_qualification:
  fixes angel body :: "'person"
    and creature bodily :: "'person \<Rightarrow> bool"
    and prior :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "prior angel body"
    "creature angel"
    "\<forall> x. bodily x \<longrightarrow> \<not> prior x body"
  shows "(\<forall> x. bodily x \<longrightarrow> \<not> prior x body) \<and> \<not> bodily angel \<and> \<not> (\<forall> x. creature x \<longrightarrow> \<not> prior x body)"
  using assms by blast

end
