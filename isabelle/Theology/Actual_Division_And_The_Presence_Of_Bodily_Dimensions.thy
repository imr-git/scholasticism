theory Actual_Division_And_The_Presence_Of_Bodily_Dimensions
  imports The_Direct_Gift_And_The_Changing_Relations_Of_Body_And_Soul
begin

lemma unlimited_possible_division_would_give_unlimited_actual_occurrences_only_if_every_possible_division_counted_as_actual:
  fixes possible actual :: "'q \<Rightarrow> bool"
  assumes "\<forall> q. possible q"
    "\<forall> q. possible q \<longrightarrow> actual q"
  shows "\<forall> q. actual q"
  using assms by blast

lemma an_unbounded_range_of_possible_partition_sizes_can_exceed_the_finite_count_of_actual_parts:
  fixes actualCount :: "nat"
    and possibleCount :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. \<exists> k. n < k \<and> possibleCount k"
  shows "\<exists> k. possibleCount k \<and> actualCount < k \<and> actualCount \<noteq> k"
proof -
  obtain k where greater: "actualCount < k" and potential: "possibleCount k" using assms(1)[rule_format, of actualCount] by blast
  have different: "actualCount \<noteq> k" using greater by auto
  from potential greater different show ?thesis by blast
qed

lemma the_organic_parts_objection_requires_their_bodily_separation_to_be_reproduced_in_the_locations_of_the_host:
  fixes eye ear :: "'p"
    and bodilyLocation signLocation :: "'p \<Rightarrow> 'l"
  assumes "bodilyLocation eye \<noteq> bodilyLocation ear"
    "\<forall> x y. signLocation x = signLocation y \<longrightarrow> bodilyLocation x = bodilyLocation y"
  shows "signLocation eye \<noteq> signLocation ear"
  using assms by blast

lemma retained_organic_distance_in_the_body_does_not_make_the_signs_positions_a_copy_of_its_own_positions:
  fixes eye ear :: "'p"
    and bodilyLocation signLocation :: "'p \<Rightarrow> 'l"
  assumes "bodilyLocation eye \<noteq> bodilyLocation ear"
    "signLocation eye = signLocation ear"
  shows "\<not> (\<forall> x y. signLocation x = signLocation y \<longrightarrow> bodilyLocation x = bodilyLocation y)"
  using assms by blast

lemma retaining_true_bodily_nature_would_exclude_whole_presence_in_a_part_if_every_presence_were_locally_extended:
  fixes body :: "'b"
    and trulyBodily alwaysExtended whollyUnderPart :: "'b \<Rightarrow> bool"
  assumes "trulyBodily body"
    "\<forall> b. trulyBodily b \<longrightarrow> alwaysExtended b"
    "\<forall> b. alwaysExtended b \<longrightarrow> \<not> whollyUnderPart b"
  shows "\<not> whollyUnderPart body"
  using assms by blast

lemma one_whole_body_can_be_present_to_two_parts_without_the_parts_becoming_one_thing:
  fixes first second :: "'p"
    and body :: "'b"
    and under :: "'b \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<forall> p. under body p"
    "first \<noteq> second"
  shows "\<exists> b. under b first \<and> under b second \<and> first \<noteq> second"
  by (rule presence_in_each_portion_does_not_require_dividing_the_body_into_different_referents[where first=first and second=second and body=body and presentUnder=under, OF assms(1-2)])

lemma unequally_sized_distributed_portions_can_give_the_same_whole_christ:
  fixes first second :: "'p"
    and portion :: "'p \<Rightarrow> nat"
    and given :: "'p \<Rightarrow> 'b"
    and christ :: "'b"
  assumes "portion first \<noteq> portion second"
    "given first = christ"
    "given second = christ"
  shows "given first = given second \<and> \<not> (\<forall> p q. given p = given q \<longrightarrow> portion p = portion q)"
  by (rule unequal_quantities_of_the_species_can_be_received_while_the_whole_body_remains_one_for_both_recipients[where first=first and second=second and portion=portion and receivedBody=given and christ=christ, OF assms(1-3)])

lemma one_consecration_can_ground_whole_presence_even_in_a_part_not_yet_separated:
  fixes potentialPart brokenPart :: "'p"
    and withinConsecration detached wholePresent :: "'p \<Rightarrow> bool"
  assumes "withinConsecration potentialPart \<and> withinConsecration brokenPart"
    "\<not> detached potentialPart"
    "\<forall> p. withinConsecration p \<longrightarrow> wholePresent p"
  shows "(wholePresent potentialPart \<and> wholePresent brokenPart) \<and> \<not> (\<forall> p. wholePresent p \<longrightarrow> detached p)"
  using assms by blast

lemma the_exclusion_of_dimensions_from_a_part_depends_on_predicating_them_in_their_own_dimensional_mode:
  fixes sign :: "'s"
    and hasDimensions measuredInPart :: "'s \<Rightarrow> bool"
  assumes "\<not> measuredInPart sign"
    "\<forall> s. hasDimensions s \<longrightarrow> measuredInPart s"
  shows "\<not> hasDimensions sign"
  using assms by blast

lemma presence_by_concomitance_assigns_the_dimensions_the_mode_of_the_substance_that_is_directly_present:
  fixes body quantity :: "'r"
    and substantial spatial :: "'m"
    and mode :: "'r \<Rightarrow> 'm"
  assumes "mode body = substantial"
    "mode quantity = mode body"
    "substantial \<noteq> spatial"
  shows "mode quantity = substantial \<and> mode quantity \<noteq> spatial"
  using assms by metis

lemma the_exclusion_of_two_locally_extended_quantities_reaches_the_second_quantity_only_if_its_presence_is_locally_extended:
  fixes sign :: "'s"
    and quantityOfBody occupiedTwice :: "'s \<Rightarrow> bool"
  assumes "\<not> occupiedTwice sign"
    "\<forall> s. quantityOfBody s \<longrightarrow> occupiedTwice s"
  shows "\<not> quantityOfBody sign"
  using assms by blast

lemma the_objection_to_two_local_quantities_does_not_reach_quantity_present_through_a_different_relation:
  fixes signQuantity bodyQuantity :: "'q"
    and reallyPresent commensurate :: "'q \<Rightarrow> bool"
  assumes "commensurate signQuantity"
    "reallyPresent bodyQuantity \<and> \<not> commensurate bodyQuantity"
  shows "signQuantity \<noteq> bodyQuantity \<and> \<not> (\<forall> q. reallyPresent q \<longrightarrow> commensurate q)"
  using assms by metis

lemma a_greater_dimension_would_extend_beyond_the_sign_under_a_rule_based_on_juxtaposed_measures:
  fixes body :: "'q"
    and greater placedSideBySide extendsBeyond :: "'q \<Rightarrow> bool"
  assumes "greater body"
    "\<forall> q. greater q \<longrightarrow> placedSideBySide q \<longrightarrow> extendsBeyond q"
    "\<not> extendsBeyond body"
  shows "\<not> placedSideBySide body"
  using assms by blast

lemma inequality_of_measures_does_not_locate_a_body_beyond_the_sign_without_the_premise_of_commensuration:
  fixes body :: "'q"
    and exceedsMeasure commensurate projectsBeyond :: "'q \<Rightarrow> bool"
  assumes "exceedsMeasure body"
    "\<not> commensurate body"
    "\<forall> q. projectsBeyond q \<longrightarrow> commensurate q"
  shows "exceedsMeasure body \<and> \<not> projectsBeyond body"
  using assms by blast

lemma inseparability_in_being_supplies_the_concomitant_presence_of_bodily_quantity:
  fixes sign :: "'s"
    and body quantity :: "'r"
    and direct :: "'s \<Rightarrow> 'r \<Rightarrow> bool"
    and joined :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "direct sign body"
    "joined body quantity"
  shows "\<exists> termGiven. direct sign termGiven \<and> joined termGiven quantity"
proof -
  have subordinate: "presentByConcomitance direct joined sign quantity" by (rule real_union_with_the_body_accounts_for_presence_of_dimensive_quantity[where sign=sign and body=body and quantity=quantity and direct=direct and joined=joined, OF assms(1,2)])
  from subordinate show ?thesis unfolding presentByConcomitance_def by blast
qed

end
