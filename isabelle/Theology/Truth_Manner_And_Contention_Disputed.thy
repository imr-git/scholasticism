theory Truth_Manner_And_Contention_Disputed
  imports Concord_Disagreement_And_Vainglory_Disputed Charity_And_Contention
begin

lemma the_argument_from_the_disciples_dispute_in_luke_relies_on_their_presumed_spiritual_condition:
  fixes dispute actOfSpiritualPerson mortal :: "'a \<Rightarrow> bool"
    and struggleForPrecedence :: "'a"
  assumes "dispute struggleForPrecedence"
    "actOfSpiritualPerson struggleForPrecedence"
    "\<forall> a. actOfSpiritualPerson a \<longrightarrow> \<not> mortal a"
  shows "\<exists> a. dispute a \<and> \<not> mortal a"
  using assms by blast

lemma the_objection_from_philippians_transfers_pauls_joy_in_proclamation_to_the_preachers_contention:
  fixes rejoicesIn mortal :: "'a \<Rightarrow> bool"
    and proclamation rivalry :: "'a"
  assumes "rejoicesIn proclamation"
    "rejoicesIn proclamation \<longrightarrow> rejoicesIn rivalry"
    "\<forall> a. rejoicesIn a \<longrightarrow> \<not> mortal a"
  shows "\<not> mortal rivalry"
  using assms by blast

lemma an_argument_for_truth_in_a_disputation_can_qualify_as_contention_in_a_broad_rhetorical_sense:
  fixes verbalContest orderedToGood mortal :: "'a \<Rightarrow> bool"
    and defense :: "'a"
  assumes "verbalContest defense"
    "orderedToGood defense"
    "\<forall> a. orderedToGood a \<longrightarrow> \<not> mortal a"
  shows "\<exists> a. verbalContest a \<and> \<not> mortal a"
  using assms by blast

lemma jobs_questioning_supplies_an_instance_when_contention_is_taken_broadly_as_disputation:
  fixes calledDispute speaksRightly mortal :: "'a \<Rightarrow> bool"
    and jobsWords :: "'a"
  assumes "calledDispute jobsWords"
    "speaksRightly jobsWords"
    "\<forall> a. speaksRightly a \<longrightarrow> \<not> mortal a"
  shows "\<exists> a. calledDispute a \<and> \<not> mortal a"
  using assms by blast

lemma the_opposing_argument_joins_the_prohibition_in_second_timothy_to_the_kingdom_language_in_galatians:
  fixes condemnedContention prohibited excludesFromKingdom mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. condemnedContention a \<longrightarrow> prohibited a"
    "\<forall> a. condemnedContention a \<longrightarrow> excludesFromKingdom a"
    "\<forall> a. prohibited a \<longrightarrow> excludesFromKingdom a \<longrightarrow> mortal a"
  shows "\<forall> a. condemnedContention a \<longrightarrow> mortal a"
  using assms by blast

lemma sincere_belief_in_ones_position_can_coexist_with_a_disordered_dispute_about_precedence:
  fixes sincere fittingSubject fullyOrdered :: "'a \<Rightarrow> bool"
    and dispute :: "'a"
  assumes "sincere dispute"
    "\<not> fittingSubject dispute"
    "\<forall> a. fullyOrdered a \<longrightarrow> fittingSubject a"
  shows "sincere dispute \<and> \<not> fullyOrdered dispute"
  using assms by blast

lemma pauls_joy_in_proclamation_does_not_identify_its_good_result_with_an_injurious_intention:
  fixes approves :: "'a \<Rightarrow> bool"
    and preaching troubleForPaul :: "'a"
  assumes "approves preaching"
    "\<not> approves troubleForPaul"
  shows "preaching \<noteq> troubleForPaul"
  using assms by metis

lemma judicial_or_doctrinal_sharpness_alone_does_not_identify_a_speakers_intention_to_oppose_truth:
  fixes sharp aimsAgainstTruth fullyContentious :: "'a \<Rightarrow> bool"
    and defense :: "'a"
  assumes "sharp defense"
    "\<not> aimsAgainstTruth defense"
    "\<forall> a. fullyContentious a \<longrightarrow> aimsAgainstTruth a"
  shows "sharp defense \<and> \<not> fullyContentious defense"
  using assms by blast

lemma jobs_desire_to_inquire_can_have_an_ordered_manner_and_an_end_other_than_impugning_truth:
  fixes seeksTruth addressedToGod attacksTruth excessive :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "seeksTruth speech \<and> addressedToGod speech"
    "\<forall> a. seeksTruth a \<longrightarrow> \<not> attacksTruth a"
    "\<not> excessive speech"
  shows "addressedToGod speech \<and> \<not> attacksTruth speech \<and> \<not> excessive speech"
  using assms by blast

lemma the_objection_from_first_corinthians_requires_the_association_between_zeal_and_contention_to_transfer_a_source:
  fixes associated :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and stemsFromEnvy :: "'v \<Rightarrow> bool"
    and zeal contention :: "'v"
  assumes "associated contention zeal"
    "stemsFromEnvy zeal"
    "\<forall> x y. associated x y \<longrightarrow> stemsFromEnvy y \<longrightarrow> stemsFromEnvy x"
  shows "stemsFromEnvy contention"
  using assms by blast

lemma the_objection_from_clamor_transfers_the_origin_of_the_vocal_manner_to_the_whole_contest:
  fixes manner :: "'a \<Rightarrow> 'm"
    and fromAnger :: "'m \<Rightarrow> bool"
    and angerExplainsAct :: "'a \<Rightarrow> bool"
    and contest :: "'a"
    and clamor :: "'m"
  assumes "manner contest = clamor"
    "fromAnger clamor"
    "\<forall> a. fromAnger (manner a) \<longrightarrow> angerExplainsAct a"
  shows "angerExplainsAct contest"
  using assms by metis

lemma the_objection_about_ignorance_requires_knowledge_to_be_necessary_for_every_effect_of_vainglory:
  fixes sufficientlyInformed causedByVainglory :: "'a \<Rightarrow> bool"
    and contest :: "'a"
  assumes "\<not> sufficientlyInformed contest"
    "\<forall> a. causedByVainglory a \<longrightarrow> sufficientlyInformed a"
  shows "\<not> causedByVainglory contest"
  using assms by blast

lemma the_attribution_to_gregory_gives_vainglory_as_a_source_in_the_genealogy_of_contention:
  fixes listedDaughter sourceOf :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and contention vainglory :: "'v"
  assumes "listedDaughter contention vainglory"
    "\<forall> d s. listedDaughter d s \<longrightarrow> sourceOf s d"
  shows "sourceOf vainglory contention"
  using assms by blast

lemma the_priority_of_the_end_over_departure_applies_to_contention_as_it_applies_to_discord:
  fixes grounds :: "'v \<Rightarrow> 'r"
    and prior :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and principalOver :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and envy vainglory :: "'v"
    and departure ownView :: "'r"
  assumes "grounds envy = departure"
    "grounds vainglory = ownView"
    "prior ownView departure"
    "\<forall> v w. prior (grounds v) (grounds w) \<longrightarrow> principalOver v w"
  shows "principalOver vainglory envy"
  using assms by (rule the_end_of_discord_and_the_starting_point_of_separation_assign_sources_under_different_respects)

lemma the_cause_of_an_instrumental_manner_need_not_be_the_source_that_specifies_a_dispute_by_its_end:
  fixes causeOfManner causeOfEnd :: "'a \<Rightarrow> 'v"
    and speech :: "'a"
    and anger vainglory :: "'v"
  assumes "causeOfManner speech = anger"
    "causeOfEnd speech = vainglory"
    "anger \<noteq> vainglory"
  shows "causeOfManner speech \<noteq> causeOfEnd speech"
  using assms by metis

lemma vainglory_may_take_even_humility_as_an_occasion_without_making_humility_its_direct_cause:
  fixes good occasionOfPride directCauseOfPride :: "'g \<Rightarrow> bool"
    and humility :: "'g"
  assumes "good humility"
    "occasionOfPride humility"
    "\<forall> g. good g \<longrightarrow> \<not> directCauseOfPride g"
  shows "\<not> (\<forall> g. occasionOfPride g \<longrightarrow> directCauseOfPride g)"
  using assms by blast

end
