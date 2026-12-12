theory The_Obligation_To_Seek_Baptism_And_The_Absence_Of_Its_Outward_Act
  imports Aquinas_TertiaBaptismalReception The_Act_Of_The_Minister_And_The_Care_Of_The_Sponsor
begin

lemma the_possibility_of_salvation_before_the_coming_of_christ_implies_no_later_baptismal_obligation_only_if_the_same_visible_sign_is_required_in_both_periods:
  fixes earlier later :: "'t"
    and baptismRequired :: "'t \<Rightarrow> bool"
  assumes "\<not> baptismRequired earlier"
    "baptismRequired later \<longrightarrow> baptismRequired earlier"
  shows "\<not> baptismRequired later"
  using assms by blast

lemma the_requirement_of_faith_can_persist_while_the_visible_sign_of_future_or_present_fulfillment_changes:
  fixes earlier later :: "'t"
    and requiresFaith requiresBaptism :: "'t \<Rightarrow> bool"
  assumes "requiresFaith earlier \<and> requiresFaith later"
    "\<not> requiresBaptism earlier \<and> requiresBaptism later"
  shows "(requiresFaith earlier \<and> requiresFaith later) \<and> \<not> (\<forall> t. requiresFaith t \<longrightarrow> requiresBaptism t) \<and> earlier \<noteq> later"
  using assms by blast

lemma the_inference_from_the_parents_remission_to_the_childs_exemption_requires_renewal_in_the_same_respect_as_generation:
  fixes parent child :: "'p"
    and remitted owesRemedy :: "'p \<Rightarrow> bool"
    and descends :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "remitted parent"
    "descends child parent"
    "\<forall> p c. remitted p \<longrightarrow> descends c p \<longrightarrow> \<not> owesRemedy c"
  shows "\<not> owesRemedy child"
  using assms by blast

lemma the_parents_renewal_in_spirit_and_generation_according_to_flesh_distinguish_remission_from_the_end_of_transmission:
  fixes parent :: "'p"
    and freed transmits :: "'p \<Rightarrow> bool"
  assumes "freed parent"
    "transmits parent"
  shows "\<not> (\<forall> p. freed p \<longrightarrow> \<not> transmits p)"
  by (rule the_person_freed_from_inherited_guilt_can_still_transmit_the_inherited_condition_to_a_child[where parent=parent and freed=freed and transmits=transmits, OF assms(1,2)])

lemma prior_sanctification_could_obviate_baptism_only_if_cleansing_from_guilt_exhausted_its_effects:
  fixes prophet :: "'p"
    and alreadySanctified baptismOwed :: "'p \<Rightarrow> bool"
  assumes "alreadySanctified prophet"
    "\<forall> p. alreadySanctified p \<longrightarrow> \<not> baptismOwed p"
  shows "\<not> baptismOwed prophet"
  using assms by blast

lemma prematurely_identifying_inward_sanctification_with_the_baptismal_mark_would_erase_the_distinction_in_the_case_of_the_prophet:
  fixes prophet :: "'p"
    and born baptized sanctified marked :: "'p \<Rightarrow> bool"
  assumes "\<not> born prophet"
    "sanctified prophet"
    "\<forall> p. baptized p \<longrightarrow> born p"
    "\<forall> p. marked p \<longrightarrow> baptized p"
  shows "(sanctified prophet \<and> \<not> marked prophet) \<and> \<not> (\<forall> p. sanctified p \<longrightarrow> marked p)"
proof -
  have prior: "sanctified prophet \<and> \<not> baptized prophet" by (rule exceptional_prenatal_sanctification_does_not_establish_prenatal_baptism[where prophet=prophet and born=born and baptized=baptized and sanctified=sanctified, OF assms(1-3)])
  from prior assms(4) show ?thesis by blast
qed

lemma the_claim_about_the_way_of_salvation_has_to_be_read_with_the_following_articles_distinction_between_act_and_desire:
  fixes person :: "'p"
    and needsUnion appointed owesBaptism :: "'p \<Rightarrow> bool"
  assumes "needsUnion person"
    "appointed person"
    "\<forall> p. needsUnion p \<longrightarrow> appointed p \<longrightarrow> owesBaptism p"
  shows "owesBaptism person"
  by (rule the_need_for_incorporation_and_the_institution_of_baptism_ground_an_obligation[where person=person and needsUnionWithChrist=needsUnion and baptismAppointedFor=appointed and owesBaptism=owesBaptism, OF assms(1-3)])

lemma the_exclusion_from_the_kingdom_yields_an_absolute_requirement_of_visible_washing_if_new_birth_has_only_that_sense:
  fixes saved enters reborn washed :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. saved p \<longrightarrow> enters p"
    "\<forall> p. enters p \<longrightarrow> reborn p"
    "\<forall> p. reborn p \<longrightarrow> washed p"
  shows "\<forall> p. saved p \<longrightarrow> washed p"
  using assms by blast

lemma the_circumcision_of_the_heart_in_romans_two_supports_distinguishing_inward_union_from_actual_washing:
  fixes catechumen :: "'p"
    and hasWashing desiresInCharity united :: "'p \<Rightarrow> bool"
  assumes "\<not> hasWashing catechumen"
    "desiresInCharity catechumen"
    "\<forall> p. desiresInCharity p \<longrightarrow> united p"
  shows "united catechumen \<and> \<not> hasWashing catechumen"
  by (rule want_of_the_rite_is_compatible_with_a_desire_that_unites_to_christ[where catechumen=catechumen and hasWashing=hasWashing and desiresInCharity=desiresInCharity and unitedMentally=united, OF assms(1-3)])

lemma the_exception_for_martyrdom_in_gennadius_would_exclude_other_catechumens_if_failure_to_enter_immediately_meant_final_loss:
  fixes catechumen :: "'p"
    and immediate eventual :: "'p \<Rightarrow> bool"
  assumes "\<not> immediate catechumen"
    "\<forall> p. eventual p \<longrightarrow> immediate p"
  shows "\<not> eventual catechumen"
  using assms by blast

lemma eventual_salvation_with_a_remaining_debt_is_distinct_from_immediate_entrance_after_full_release:
  fixes catechumen :: "'p"
    and finallySaved hasRemainingDebt immediateEntry :: "'p \<Rightarrow> bool"
  assumes "finallySaved catechumen"
    "hasRemainingDebt catechumen"
    "\<forall> p. immediateEntry p \<longrightarrow> \<not> hasRemainingDebt p"
  shows "finallySaved catechumen \<and> \<not> immediateEntry catechumen"
  using assms by blast

lemma aristotles_definition_of_the_necessary_yields_actual_washing_only_after_the_necessary_item_has_been_identified:
  fixes saved hasNecessaryCondition actuallyWashed :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. saved p \<longrightarrow> hasNecessaryCondition p"
    "\<forall> p. hasNecessaryCondition p \<longrightarrow> actuallyWashed p"
  shows "\<forall> p. saved p \<longrightarrow> actuallyWashed p"
  using assms by blast

lemma necessity_of_baptism_in_act_or_in_desire_leaves_open_which_disjunct_is_present:
  fixes catechumen :: "'p"
    and saved washed desires :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. saved p \<longrightarrow> washed p \<or> desires p"
    "saved catechumen \<and> \<not> washed catechumen"
  shows "desires catechumen \<and> \<not> (\<forall> p. saved p \<longrightarrow> washed p)"
  using assms by blast

lemma augustines_distinction_on_leviticus_allows_the_outward_consecration_without_its_saving_fruit_when_the_inward_gift_is_absent:
  fixes god moses :: "'a"
    and rite :: "'r"
    and outward inward :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
    and fruit :: "'r \<Rightarrow> bool"
  assumes "outward moses rite"
    "\<forall> r. fruit r \<longrightarrow> inward god r"
    "\<not> inward god rite"
  shows "outward moses rite \<and> \<not> fruit rite \<and> \<not> (\<forall> r. outward moses r \<longrightarrow> fruit r)"
  by (rule the_visible_sanctification_attributed_to_moses_yields_no_spiritual_fruit_without_the_inward_gift[where god=god and moses=moses and rite=rite and outward=outward and inward=inward and fruit=fruit, OF assms(1-3)])

lemma ambroses_witness_to_valentinian_supplies_the_inward_gift_without_water_independently_of_the_thiefs_baptismal_history:
  fixes valentinian :: "'p"
    and desired prevented receivedGrace baptized :: "'p \<Rightarrow> bool"
  assumes "desired valentinian"
    "prevented valentinian"
    "\<forall> p. desired p \<longrightarrow> prevented p \<longrightarrow> receivedGrace p"
    "\<forall> p. prevented p \<longrightarrow> \<not> baptized p"
  shows "\<exists> p. receivedGrace p \<and> \<not> baptized p"
  by (rule uncertainty_about_the_thiefs_baptism_does_not_remove_the_independent_case_of_valentinian[where valentinian=valentinian and desired=desired and prevented=prevented and receivedGrace=receivedGrace and baptized=baptized, OF assms(1-4)])

end
