theory Aquinas_SharedSightAndTheBodyThroughWhichAMessengerAppears
  imports Aquinas_TheBodilyInstrumentAndTheNatureOfItsUser
begin

lemma the_objection_from_superfluity_requires_every_purpose_of_assuming_a_body_to_remedy_a_need_of_the_messenger:
  fixes showing :: "'kind"
    and chosen purposeful suppliesAgentNeed :: "'kind \<Rightarrow> bool"
  assumes "\<not> suppliesAgentNeed showing"
    "\<forall> x. chosen x \<longrightarrow> purposeful x"
    "\<forall> x. purposeful x \<longrightarrow> suppliesAgentNeed x"
  shows "\<not> purposeful showing \<and> \<not> chosen showing"
  using assms by blast

lemma the_distinction_between_bodies_moved_and_bodies_assumed_excludes_identification_with_motion_alone:
  fixes ordinary :: "'kind"
    and moves takes informs :: "'kind \<Rightarrow> bool"
  assumes "moves ordinary"
    "\<not> takes ordinary"
    "\<forall> x. takes x \<longrightarrow> informs x \<or> (\<forall> y. moves y \<longrightarrow> takes y)"
    "\<forall> x. \<not> informs x"
  shows "\<not> (\<forall> y. moves y \<longrightarrow> takes y) \<and> (\<forall> x. \<not> takes x)"
  using assms by blast

lemma the_four_element_objection_excludes_a_candidate_only_when_each_proposed_material_lacks_a_required_feature:
  fixes earth water fire air quick safe shaped candidate :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. earth x \<or> water x \<or> fire x \<or> air x"
    "\<forall> x. earth x \<or> water x \<longrightarrow> \<not> quick x"
    "\<forall> x. fire x \<longrightarrow> \<not> safe x"
    "\<forall> x. air x \<longrightarrow> \<not> shaped x"
    "\<forall> x. candidate x \<longrightarrow> quick x \<and> safe x \<and> shaped x"
  shows "\<not> (\<exists> x. candidate x)"
  using assms by blast

lemma the_singular_address_of_the_lord_at_mamre_does_not_pick_out_one_visitor_as_christ_when_lot_also_addresses_two_in_the_singular:
  fixes mamre sodom :: "'kind"
    and singular onePersonallyChrist :: "'kind \<Rightarrow> bool"
    and visitors :: "'kind \<Rightarrow> nat"
  assumes "singular mamre \<and> visitors mamre = 3"
    "singular sodom \<and> visitors sodom = 2"
    "\<not> onePersonallyChrist sodom"
  shows "(visitors mamre \<noteq> visitors sodom \<and> singular sodom) \<and> \<not> (\<forall> e. singular e \<longrightarrow> onePersonallyChrist e)"
  proof -
  have "visitors mamre = 3" "visitors sodom = 2" using assms by auto
  then have "visitors mamre \<noteq> visitors sodom" by simp
  then show ?thesis using assms by blast
qed

lemma the_lord_can_be_manifest_through_the_visitors_without_making_the_visible_shape_the_divine_essence:
  fixes garment transformed god :: "'kind"
    and visible mutable :: "'kind \<Rightarrow> bool"
  assumes "visible garment"
    "visible transformed"
    "\<forall> x. visible x \<longrightarrow> mutable x"
    "\<not> mutable god"
  shows "(garment \<noteq> god \<and> transformed \<noteq> god) \<and> \<not> (\<forall> x. visible x \<longrightarrow> x = god)"
  using the_immutability_of_divine_essence_distinguishes_it_from_the_visible_form_in_either_angelic_hypothesis[where garment=garment and transformed=transformed and god=god and visible=visible and mutable=mutable] assms by blast

lemma two_distinct_witnesses_to_one_manifestation_exclude_its_being_only_in_the_private_imagination_of_one_observer:
  fixes first second :: "'person"
    and event :: "'kind"
    and sees privateTo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "sees first event \<and> sees second event"
    "\<forall> owner w e. privateTo owner e \<longrightarrow> sees w e \<longrightarrow> w = owner"
  shows "\<not> (\<exists> owner. privateTo owner event)"
  using assms by metis

lemma the_hospitality_narratives_support_a_common_event_without_requiring_an_explicit_sight_report_for_every_member_of_abrahams_household:
  fixes abraham sarah :: "'kind"
    and attends explicitlySeen :: "'kind \<Rightarrow> bool"
  assumes "attends abraham \<and> explicitlySeen abraham"
    "attends sarah \<and> \<not> explicitlySeen sarah"
  shows "(abraham \<noteq> sarah \<and> (\<exists> x. attends x \<and> explicitlySeen x)) \<and> \<not> (\<forall> x. attends x \<longrightarrow> explicitlySeen x)"
  using assms by metis

lemma tobits_blindness_on_the_first_visit_and_restored_sight_before_raphaels_departure_qualify_seen_by_all:
  fixes father son :: "'person"
    and arrival departure :: "'kind"
    and encounters sees :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "encounters father arrival \<and> \<not> sees father arrival"
    "sees son arrival"
    "sees father departure \<and> sees son departure"
  shows "(father \<noteq> son \<and> arrival \<noteq> departure) \<and> \<not> (\<forall> x t. encounters x t \<longrightarrow> sees x t)"
  using assms by metis

lemma a_publicly_perceptible_body_of_an_incorporeal_messenger_must_be_assumed_under_the_exhaustive_alternatives:
  fixes visitor :: "'person"
    and apparition :: "'kind"
    and publicSight bodily :: "'kind \<Rightarrow> bool"
    and natural assumed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "publicSight apparition"
    "\<forall> e. publicSight e \<longrightarrow> bodily e"
    "\<forall> e. bodily e \<longrightarrow> natural visitor e \<or> assumed visitor e"
    "\<forall> e. \<not> natural visitor e"
  shows "assumed visitor apparition \<and> \<not> (\<forall> e. \<not> assumed visitor e)"
  using a_public_angelic_apparition_requires_an_assumed_body[where visitor=visitor and appearance=apparition and publicVision=publicSight and bodilyMedium=bodily and naturallyBodied=natural and assumesFor=assumed] assms by blast

lemma an_instrument_that_makes_fellowship_intelligible_to_its_recipient_can_have_a_purpose_without_improving_the_messenger:
  fixes visit :: "'kind"
    and teachesFellowship purposeful improvesAngel :: "'kind \<Rightarrow> bool"
  assumes "teachesFellowship visit"
    "\<forall> e. teachesFellowship e \<longrightarrow> purposeful e"
    "\<not> improvesAngel visit"
  shows "(purposeful visit \<and> \<not> improvesAngel visit) \<and> \<not> (\<forall> e. purposeful e \<longrightarrow> improvesAngel e)"
  using assms by blast

lemma the_earlier_visible_appearance_can_prefigure_the_words_incarnation_while_the_two_forms_of_assumption_remain_distinct:
  fixes earlier advent :: "'kind"
    and prefigures :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and personal dismissed :: "'kind \<Rightarrow> bool"
  assumes "prefigures earlier advent"
    "dismissed earlier"
    "personal advent"
    "\<forall> e. personal e \<longrightarrow> \<not> dismissed e"
  shows "(prefigures earlier advent \<and> earlier \<noteq> advent) \<and> \<not> personal earlier"
  using assms by metis

lemma a_body_that_represents_its_mover_and_a_body_merely_moved_receive_different_verdicts_about_assumption:
  fixes ordinary sign :: "'kind"
    and moved represents assumed :: "'kind \<Rightarrow> bool"
  assumes "moved ordinary \<and> \<not> represents ordinary"
    "moved sign \<and> represents sign"
    "\<forall> x. assumed x \<longleftrightarrow> moved x \<and> represents x"
  shows "(assumed sign \<and> \<not> assumed ordinary) \<and> \<not> (\<forall> x. moved x \<longrightarrow> assumed x)"
  using assms by blast

lemma a_visible_shaped_cloud_refutes_the_claim_that_air_cannot_have_shape_or_colour_in_any_state:
  fixes rare cloud :: "'kind"
    and air shaped coloured possibleMedium :: "'kind \<Rightarrow> bool"
  assumes "air rare \<and> \<not> shaped rare"
    "air cloud \<and> shaped cloud \<and> coloured cloud"
    "\<forall> x. air x \<longrightarrow> shaped x \<longrightarrow> coloured x \<longrightarrow> possibleMedium x"
  shows "(rare \<noteq> cloud \<and> possibleMedium cloud) \<and> \<not> (\<forall> x. air x \<longrightarrow> \<not> shaped x)"
  using assms by metis

end
