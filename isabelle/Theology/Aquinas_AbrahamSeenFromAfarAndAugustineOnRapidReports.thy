theory Aquinas_AbrahamSeenFromAfarAndAugustineOnRapidReports
  imports Aquinas_RememberingTheRichMansGoodsAndSeeingTheSameStoneMoreClearly
begin

lemma ignorance_of_earthly_affairs_at_a_distant_place_does_not_isolate_distance_as_its_cause:
  fixes told untold :: "'event"
    and distance :: "'event \<Rightarrow> nat"
    and knows :: "'event \<Rightarrow> bool"
  assumes "distance told = distance untold"
    "knows told \<and> \<not> knows untold"
  shows "\<not> (\<forall> x y. distance x = distance y \<longrightarrow> (knows x \<longleftrightarrow> knows y))"
  using assms by blast

lemma receiving_early_news_from_a_faster_messenger_can_be_explained_by_earlier_arrival:
  fixes happening firstArrival secondArrival :: "nat"
  assumes "happening \<le> firstArrival"
    "firstArrival < secondArrival"
  shows "(happening \<le> firstArrival \<and> happening < secondArrival) \<and> \<not> (firstArrival < happening)"
  using assms by auto

lemma a_common_description_as_distant_does_not_transfer_the_unreality_of_a_future_event_to_a_present_distant_one:
  fixes future far :: "'event"
    and distant actual :: "'event \<Rightarrow> bool"
  assumes "distant future \<and> \<not> actual future"
    "distant far \<and> actual far"
  shows "(\<exists> x. distant x \<and> actual x) \<and> (\<exists> x. distant x \<and> \<not> actual x) \<and> future \<noteq> far"
  using assms by blast

lemma the_rich_mans_seeing_abraham_from_afar_provides_a_counterexample_to_absolute_spatial_exclusion:
  fixes rich abraham :: "'person"
    and farFrom knownBy :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "farFrom abraham rich"
    "knownBy abraham rich"
  shows "(\<exists> a b. farFrom a b \<and> knownBy a b) \<and> \<not> (\<forall> a b. farFrom a b \<longrightarrow> \<not> knownBy a b)"
  using assms by blast

lemma either_direction_of_a_sensory_exchange_requires_an_organ_which_the_separate_state_lacks:
  fixes inward outward sensoryOrgan separation :: "bool"
  assumes "inward \<longrightarrow> sensoryOrgan"
    "outward \<longrightarrow> sensoryOrgan"
    "separation \<longrightarrow> \<not> sensoryOrgan"
    "separation"
  shows "\<not> (inward \<or> outward) \<and> \<not> sensoryOrgan"
  using assms by blast

lemma when_one_communicated_form_reaches_both_locations_proximity_is_not_a_necessary_condition_of_knowledge:
  fixes near far :: "'place"
    and lightAt :: "'place \<Rightarrow> 'form"
    and accessible :: "'form \<Rightarrow> bool"
    and close :: "'place \<Rightarrow> bool"
  assumes "lightAt near = lightAt far"
    "accessible (lightAt near)"
    "\<not> close far"
  shows "accessible (lightAt far) \<and> \<not> (\<forall> p. accessible (lightAt p) \<longrightarrow> close p)"
  proof -
  have distant: "accessible (lightAt far)" using local_distance_is_irrelevant_to_the_communicated_species[where near=near and far=far and lightAt=lightAt and accessible=accessible, OF assms(1,2)] .
  show ?thesis using distant assms(3) by blast
qed

lemma holding_location_constant_while_the_determining_relation_changes_separates_the_two_explanations:
  fixes reported unreported :: "'case"
    and location :: "'case \<Rightarrow> 'place"
    and determined knows :: "'case \<Rightarrow> bool"
  assumes "location reported = location unreported"
    "determined reported \<and> \<not> determined unreported"
    "\<forall> c. knows c \<longleftrightarrow> determined c"
  shows "(knows reported \<and> \<not> knows unreported) \<and> \<not> (\<forall> x y. location x = location y \<longrightarrow> (knows x \<longleftrightarrow> knows y))"
  using assms by blast

lemma the_later_argument_for_punishment_in_fire_is_independent_of_whether_demons_have_air_bodies:
  fixes bodily incorporeal :: "'model"
    and hasAirBody punished :: "'model \<Rightarrow> bool"
  assumes "hasAirBody bodily \<and> \<not> hasAirBody incorporeal"
    "\<forall> m. hasAirBody m \<longrightarrow> punished m"
    "\<forall> m. \<not> hasAirBody m \<longrightarrow> punished m"
  shows "(punished bodily \<and> punished incorporeal) \<and> \<not> (\<forall> m. punished m \<longrightarrow> hasAirBody m) \<and> bodily \<noteq> incorporeal"
  using assms by blast

lemma observing_a_report_of_a_hidden_thought_does_not_identify_its_sensory_or_spiritual_mechanism:
  fixes sensory spiritual :: "'account"
    and accurate usesSigns :: "'account \<Rightarrow> bool"
  assumes "accurate sensory \<and> accurate spiritual"
    "usesSigns sensory \<and> \<not> usesSigns spiritual"
  shows "\<not> (\<forall> m. accurate m \<longrightarrow> usesSigns m) \<and> \<not> (\<forall> m. accurate m \<longrightarrow> \<not> usesSigns m)"
  using assms by blast

lemma a_present_distant_event_can_meet_the_actuality_condition_that_the_future_event_as_such_fails:
  fixes remote future :: "'event"
    and actual knownInItself :: "'event \<Rightarrow> bool"
  assumes "actual remote"
    "\<not> actual future"
    "\<forall> e. knownInItself e \<longrightarrow> actual e"
  shows "\<not> knownInItself future \<and> actual remote \<and> remote \<noteq> future"
  using assms by blast

end
