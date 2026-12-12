theory Aquinas_TheRealityOfASignAndTheSourceOfItsAuthority
  imports Aquinas_TheFirstOccasionAndTheImmediateSourceOfAFault
begin

lemma the_inference_from_a_lying_sign_at_the_peak_of_power_to_the_unreality_of_every_lesser_effect_requires_two_further_premises:
  fixes peak :: "'season"
    and realEffect lying :: "'season \<Rightarrow> bool"
  assumes "lying peak"
    "\<forall> t. lying t \<longrightarrow> \<not> realEffect t"
    "\<forall> t. realEffect t \<longrightarrow> realEffect peak"
  shows "(\<not> realEffect peak) \<and> (\<forall> t. \<not> realEffect t)"
  using assms by blast

lemma exclusion_of_the_human_to_animal_conversion_only_excludes_all_real_changes_if_every_such_change_requires_that_kind_of_power:
  fixes alleged other :: "'change"
    and canEffect bodily :: "'change \<Rightarrow> bool"
  assumes "\<not> canEffect alleged"
    "bodily other \<and> canEffect other"
  shows "(bodily other \<and> other \<noteq> alleged) \<and> \<not> (\<forall> c. bodily c \<longrightarrow> canEffect c \<longrightarrow> canEffect alleged)"
  using assms by metis

lemma the_same_visible_mark_cannot_decide_between_opposed_assertions_by_its_appearance_alone:
  fixes preaching imposture :: "'token"
    and visible :: "'token \<Rightarrow> 'appearance"
    and reliable :: "'token \<Rightarrow> bool"
  assumes "visible preaching = visible imposture"
    "reliable preaching \<and> \<not> reliable imposture"
  shows "preaching \<noteq> imposture \<and> \<not> (\<forall> x y. visible x = visible y \<longrightarrow> reliable x \<longrightarrow> reliable y)"
  using assms by metis

lemma the_magicians_and_moses_can_produce_visibly_similar_results_without_it_following_that_all_saints_have_the_magicians_power:
  fixes magus moses israelite :: "'agent"
    and sign :: "'sign"
    and canShow :: "'agent \<Rightarrow> 'sign \<Rightarrow> bool"
    and faithful :: "'agent \<Rightarrow> bool"
  assumes "canShow magus sign \<and> canShow moses sign"
    "faithful israelite \<and> \<not> canShow israelite sign"
  shows "(\<exists> x. faithful x \<and> \<not> canShow x sign) \<and> (canShow moses sign \<and> \<not> (\<forall> x. faithful x \<longrightarrow> canShow x sign))"
  using assms by blast

lemma the_storm_in_job_can_be_real_and_wonderful_to_a_human_observer_while_falling_within_created_power:
  fixes actor :: "'agent"
    and storm :: "'event"
    and produces :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
    and withinCreated real proper exceedsObserver :: "'event \<Rightarrow> bool"
  assumes "produces actor storm"
    "\<forall> e. produces actor e \<longrightarrow> withinCreated e"
    "real storm"
    "\<forall> e. proper e \<longrightarrow> \<not> withinCreated e"
    "exceedsObserver storm"
  shows "(real storm \<and> exceedsObserver storm \<and> \<not> proper storm) \<and> \<not> (\<forall> e. real e \<longrightarrow> exceedsObserver e \<longrightarrow> proper e)"
  using a_real_effect_of_a_demon_can_fall_short_of_miracle[where demon=actor and effect=storm and enacts=produces and withinCreatedOrder=withinCreated and genuine=real and miracle=proper, OF assms(1-4)] assms(5) by blast

lemma a_lying_sign_can_mislead_by_creating_a_false_appearance_or_by_inviting_an_untrue_conclusion_from_a_real_event:
  fixes apparition wonder :: "'event"
    and real deceives falseInference :: "'event \<Rightarrow> bool"
  assumes "\<not> real apparition \<and> deceives apparition"
    "real wonder \<and> falseInference wonder"
    "\<forall> e. falseInference e \<longrightarrow> deceives e"
  shows "(deceives apparition \<and> deceives wonder \<and> apparition \<noteq> wonder) \<and> \<not> (\<forall> e. deceives e \<longrightarrow> \<not> real e)"
  using assms by metis

lemma applying_a_natural_cause_can_produce_an_actual_change_while_an_apparent_change_beyond_its_range_requires_another_account:
  fixes reachable metamorphosis :: "'change"
    and canOccur realisedByCreature appears :: "'change \<Rightarrow> bool"
  assumes "realisedByCreature reachable"
    "\<forall> x. realisedByCreature x \<longrightarrow> canOccur x"
    "appears metamorphosis"
    "\<not> canOccur metamorphosis"
  shows "(canOccur reachable \<and> reachable \<noteq> metamorphosis) \<and> (appears metamorphosis \<and> \<not> realisedByCreature metamorphosis) \<and> \<not> (\<forall> x. appears x \<longrightarrow> realisedByCreature x)"
  using assms by metis

lemma an_image_with_the_same_visible_content_can_appear_to_two_people_without_the_inner_image_itself_becoming_a_body:
  fixes inner outer :: "'image"
    and first other :: "'viewer"
    and bearer :: "'image \<Rightarrow> 'viewer"
    and content :: "'image \<Rightarrow> 'shape"
  assumes "bearer inner = first \<and> bearer outer = other"
    "first \<noteq> other"
    "content inner = content outer"
  shows "(content inner = content outer \<and> inner \<noteq> outer) \<and> \<not> (\<forall> x y. content x = content y \<longrightarrow> x = y)"
  using assms by metis

lemma the_public_command_and_the_intended_glory_supply_two_distinct_differences_between_visibly_similar_works:
  fixes pact prayer misuse :: "'act"
    and visible :: "'act \<Rightarrow> 'appearance"
    and warrant :: "'act \<Rightarrow> 'title"
    and aim :: "'act \<Rightarrow> 'end"
  assumes "visible pact = visible prayer"
    "warrant pact \<noteq> warrant prayer"
    "warrant misuse \<noteq> warrant prayer"
    "aim pact \<noteq> aim prayer"
  shows "(pact \<noteq> prayer \<and> warrant pact \<noteq> warrant prayer \<and> aim pact \<noteq> aim prayer) \<and> \<not> (\<forall> a b. visible a = visible b \<longrightarrow> warrant a = warrant b)"
  using a_similar_visible_result_can_be_sought_by_private_pact_or_under_public_authority_without_equating_the_two_titles[where pact=pact and prayer=prayer and misuse=misuse and seen=visible and warrant=warrant, OF assms(1-3)] assms(2,4) by blast

end
