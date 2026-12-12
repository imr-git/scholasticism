theory Aquinas_ComparingTwoRankingsAndTheirReasons
  imports Aquinas_HowCommonPerfectionsGiveDifferentOrdersTheirNames
begin

lemma presiding_over_a_subordinate_can_leave_the_presiding_order_below_an_order_concerned_with_the_end_itself:
  fixes subordinate governor contemplative :: "'rank"
    and level :: "'rank \<Rightarrow> nat"
    and governs :: "'rank \<Rightarrow> 'rank \<Rightarrow> bool"
  assumes "governs governor subordinate"
    "\<forall> x y. governs x y \<longrightarrow> level y < level x"
    "level governor < level contemplative"
  shows "(level subordinate < level governor \<and> level subordinate < level contemplative) \<and> \<not> (\<forall> x y z. governs x y \<longrightarrow> level z \<le> level x)"
  using assms by (meson less_trans not_le)

lemma immediate_access_to_the_one_seated_only_establishes_the_highest_grade_if_that_access_is_exclusive:
  fixes throne cherub :: "'rank"
    and immediate further :: "'rank \<Rightarrow> bool"
  assumes "immediate throne \<and> immediate cherub"
    "further cherub \<and> \<not> further throne"
  shows "throne \<noteq> cherub \<and> \<not> (\<forall> r. immediate r \<longrightarrow> r = throne)"
  using assms by metis

lemma antecedent_knowledge_of_the_good_does_not_order_every_act_of_knowing_and_loving_by_its_worth:
  fixes apprehension adherence :: "'act"
    and earlier worth :: "'act \<Rightarrow> nat"
  assumes "earlier apprehension < earlier adherence"
    "worth apprehension < worth adherence"
  shows "apprehension \<noteq> adherence \<and> \<not> (\<forall> a b. earlier a < earlier b \<longrightarrow> worth b \<le> worth a)"
  using assms by (metis less_irrefl not_le)

lemma placing_principalities_on_opposite_sides_of_powers_excludes_one_ordering_that_preserves_both_assignments_of_the_names:
  fixes princes powers :: "'order"
    and gregory dionysius :: "'order \<Rightarrow> nat"
  assumes "gregory powers < gregory princes"
    "dionysius princes < dionysius powers"
  shows "\<not> (\<forall> a b. gregory a < gregory b \<longleftrightarrow> dionysius a < dionysius b)"
  using assms by (meson less_asym)

lemma the_two_lists_have_the_same_nine_members_while_the_fifth_position_has_two_different_names:
  shows "(\<forall>x. x \<in> set masters_ranking \<and> x \<in> set dionysian_ranking) \<and> masters_ranking \<noteq> dionysian_ranking"
  using the_nine_named_orders_agree_in_membership_but_principalities_and_virtues_exchange_places_in_the_two_lists by (metis angelic_choir.distinct)

lemma the_pauline_lists_support_different_middle_terms_but_preserve_dominions_above_powers_in_both_comparisons:
  fixes dominions virtues powers princes :: "'order"
    and eph col :: "'order \<Rightarrow> 'order \<Rightarrow> bool"
  assumes "eph dominions virtues \<and> eph virtues powers"
    "col dominions princes \<and> col princes powers"
    "\<forall> x y z. eph x y \<longrightarrow> eph y z \<longrightarrow> eph x z"
    "\<forall> x y z. col x y \<longrightarrow> col y z \<longrightarrow> col x z"
  shows "(eph dominions powers \<and> col dominions powers) \<and> (eph virtues powers \<and> col princes powers)"
  using the_two_authorities_order_middle_ranks_differently[where dominions=dominions and virtues=virtues and powers=powers and principalities=princes and dionysian=eph and gregorian=col, OF assms] assms(1,2) by blast

lemma an_execution_can_depend_on_a_general_disposition_and_through_it_on_the_end_that_explains_the_work:
  fixes endOfWork plan performance :: "'stage"
    and depends :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes "depends performance plan \<and> depends plan endOfWork"
    "\<forall> x y z. depends x y \<longrightarrow> depends y z \<longrightarrow> depends x z"
    "\<forall> x. \<not> depends x x"
  shows "(depends performance endOfWork \<and> depends performance plan) \<and> performance \<noteq> endOfWork"
  using assms by metis

lemma three_degrees_of_access_to_a_ruler_distinguish_admission_knowledge_of_counsels_and_close_adherence:
  fixes first second third :: "'courtier"
    and admitted informed attached :: "'courtier \<Rightarrow> bool"
  assumes "admitted first \<and> \<not> informed first"
    "informed second \<and> \<not> attached second"
    "attached third"
    "\<forall> x. informed x \<longrightarrow> admitted x"
    "\<forall> x. attached x \<longrightarrow> informed x"
  shows "(admitted third \<and> informed third) \<and> \<not> (\<forall> x. admitted x \<longrightarrow> informed x) \<and> \<not> (\<forall> x. informed x \<longrightarrow> attached x)"
  using assms by blast

lemma providing_the_power_to_perform_a_directive_and_ordering_its_execution_are_distinct_requirements_of_the_one_work:
  fixes waiting completed :: "'work"
    and commanded enabled arranged performed :: "'work \<Rightarrow> bool"
  assumes "commanded waiting \<and> enabled waiting \<and> \<not> arranged waiting"
    "commanded completed \<and> enabled completed \<and> arranged completed"
    "\<forall> w. performed w \<longleftrightarrow> commanded w \<and> enabled w \<and> arranged w"
  shows "(enabled waiting \<and> \<not> performed waiting) \<and> performed completed \<and> \<not> (\<forall> w. enabled w \<longrightarrow> performed w)"
  using assms by blast

lemma adjacency_can_preserve_a_resemblance_between_ranks_without_assigning_them_one_undifferentiated_office:
  fixes power prince :: "'rank"
    and sharedWork :: "'work"
    and arranges leads :: "'task"
    and office :: "'rank \<Rightarrow> 'task"
    and concerns :: "'rank \<Rightarrow> 'work \<Rightarrow> bool"
  assumes "concerns power sharedWork \<and> concerns prince sharedWork"
    "office power = arranges \<and> office prince = leads"
    "arranges \<noteq> leads"
  shows "(concerns power sharedWork \<and> concerns prince sharedWork) \<and> power \<noteq> prince \<and> \<not> (\<forall> a b w. concerns a w \<longrightarrow> concerns b w \<longrightarrow> office a = office b)"
  using assms by metis

lemma gregorys_ranking_by_the_recipient_of_a_ministry_orders_jurisdiction_over_good_spirits_hostile_spirits_and_bodies:
  fixes prince power virtue :: "'office"
    and goodSpirits hostileSpirits bodies :: "'recipient"
    and serves :: "'office \<Rightarrow> 'recipient"
    and rank :: "'recipient \<Rightarrow> nat"
  assumes "serves prince = goodSpirits \<and> serves power = hostileSpirits \<and> serves virtue = bodies"
    "rank bodies < rank hostileSpirits \<and> rank hostileSpirits < rank goodSpirits"
  shows "(rank (serves virtue) < rank (serves power) \<and> rank (serves power) < rank (serves prince)) \<and> rank (serves virtue) < rank (serves prince)"
  using assms by (metis less_trans)

lemma precedence_in_ruling_a_subordinate_drawn_from_subjection_to_god_does_not_reverse_the_order_of_its_grounds:
  fixes ruling adherence :: "'ground"
    and depends :: "'ground \<Rightarrow> 'ground \<Rightarrow> bool"
  assumes "depends ruling adherence"
    "\<forall> x y z. depends x y \<longrightarrow> depends y z \<longrightarrow> depends x z"
    "\<forall> x. \<not> depends x x"
  shows "ruling \<noteq> adherence \<and> \<not> depends adherence ruling"
  using assms by metis

lemma shared_immediate_access_to_god_allows_a_cherub_or_seraph_to_exceed_a_throne_in_a_further_respect:
  fixes throne cherub seraph :: "'rank"
    and immediate :: "'rank \<Rightarrow> bool"
    and grade :: "'rank \<Rightarrow> nat"
  assumes "immediate throne \<and> immediate cherub \<and> immediate seraph"
    "grade throne < grade cherub \<and> grade cherub < grade seraph"
  shows "(immediate throne \<and> immediate seraph \<and> grade throne < grade seraph) \<and> \<not> (\<forall> a b. immediate a \<longrightarrow> immediate b \<longrightarrow> grade b \<le> grade a)"
  using assms by (meson less_trans not_le)

lemma the_comparison_of_love_and_knowledge_changes_with_the_relative_dignity_of_their_object_and_thus_allows_the_seraphic_precedence:
  fixes god bodily :: "'kind"
    and above below love knowledge :: "'kind \<Rightarrow> bool"
  assumes "above god"
    "below bodily"
    "\<forall> x. above x \<longrightarrow> love x"
    "\<forall> x. below x \<longrightarrow> knowledge x"
    "\<forall> x. love x \<longrightarrow> \<not> knowledge x"
  shows "(love god \<and> \<not> knowledge god) \<and> (knowledge bodily \<and> \<not> love bodily) \<and> god \<noteq> bodily"
  using love_of_god_and_knowledge_of_a_bodily_good_can_each_have_precedence_in_the_respective_comparison[where god=god and bodily=bodily and above=above and below=below and favorLove=love and favorKnowledge=knowledge, OF assms] assms(5) by metis

lemma gregory_and_dionysius_can_agree_on_functions_at_two_positions_while_using_the_names_virtues_and_principalities_in_reverse:
  fixes virtues princes :: "'name"
    and strength prepare :: "'office"
    and gregory dionysius :: "'name \<Rightarrow> 'office"
  assumes "gregory princes = strength \<and> dionysius virtues = strength"
    "gregory virtues = prepare \<and> dionysius princes = prepare"
    "strength \<noteq> prepare"
  shows "(gregory princes = dionysius virtues \<and> gregory virtues = dionysius princes) \<and> gregory princes \<noteq> dionysius princes \<and> gregory virtues \<noteq> dionysius virtues"
  using assms by metis

end
