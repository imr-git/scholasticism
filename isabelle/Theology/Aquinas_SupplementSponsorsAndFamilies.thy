theory Aquinas_SupplementSponsorsAndFamilies
  imports Aquinas_SupplementSacramentalKinship
begin

lemma a_sponsor_looks_like_a_bystander_only_if_receiving_the_child_is_excluded_from_participation_in_spiritual_generation:
  fixes sponsor :: "'e"
    and cooperatesInGeneration spiritualKin :: "'e \<Rightarrow> bool"
  assumes "\<not> cooperatesInGeneration sponsor"
      "(\<forall> x. spiritualKin x \<longrightarrow> cooperatesInGeneration x)"
  shows "\<not> spiritualKin sponsor"
  using assms by blast

lemma the_inadequacy_of_teaching_alone_would_exclude_a_sponsor_only_if_the_sponsors_office_were_exhausted_by_teaching:
  fixes sponsor :: "'e"
    and onlyTeaching spiritualKin :: "'e \<Rightarrow> bool"
  assumes "onlyTeaching sponsor"
      "(\<forall> x. onlyTeaching x \<longrightarrow> \<not> spiritualKin x)"
  shows "\<not> spiritualKin sponsor"
  using assms by blast

lemma the_unbaptized_counterexample_excludes_sufficiency_of_a_bare_bodily_action:
  fixes person :: "'e"
    and physicallyReceives canContractKinship :: "'e \<Rightarrow> bool"
  assumes "physicallyReceives person \<and> \<not> canContractKinship person"
  shows "\<not> ((\<forall> x. physicallyReceives x \<longrightarrow> canContractKinship x))"
  using assms by blast

lemma the_received_definition_includes_the_sponsor_who_holds_the_recipient_for_a_relevant_sacrament:
  fixes sponsor child :: "'e"
    and holdsForRite spiritualKin :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "holdsForRite sponsor child"
      "(\<forall> x y. holdsForRite x y \<longrightarrow> spiritualKin x y)"
  shows "spiritualKin sponsor child"
  using assms by blast

lemma the_minister_and_sponsor_can_contribute_under_different_representative_roles_to_one_recipient:
  fixes minister sponsor child :: "'e"
    and representsDivineMinister representsChurch :: "'e \<Rightarrow> bool"
    and related :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "representsDivineMinister minister"
      "representsChurch sponsor"
      "(\<forall> x. representsDivineMinister x \<longrightarrow> related x child)"
      "(\<forall> x. representsChurch x \<longrightarrow> related x child)"
  shows "related minister child \<and> related sponsor child"
  using assms by blast

lemma generation_as_a_ground_distinguishes_the_sponsors_case_from_instruction_by_itself:
  fixes sponsor teacher :: "'e"
    and instructs cooperatesInGeneration spiritualKin :: "'e \<Rightarrow> bool"
  assumes "instructs teacher \<and> \<not> cooperatesInGeneration teacher"
      "instructs sponsor \<and> cooperatesInGeneration sponsor"
      "(\<forall> x. spiritualKin x \<longleftrightarrow> cooperatesInGeneration x)"
  shows "spiritualKin sponsor \<and> \<not> spiritualKin teacher"
  using assms by blast

lemma permission_to_baptize_in_the_relevant_case_does_not_itself_make_the_minister_eligible_to_represent_the_church_as_sponsor:
  fixes unbaptized :: "'e"
    and mayBaptize churchMember maySponsor canAcquireKinship :: "'e \<Rightarrow> bool"
  assumes "mayBaptize unbaptized"
      "\<not> churchMember unbaptized"
      "(\<forall> x. maySponsor x \<longrightarrow> churchMember x)"
      "(\<forall> x. canAcquireKinship x \<longrightarrow> churchMember x)"
  shows "mayBaptize unbaptized \<and> \<not> maySponsor unbaptized \<and> \<not> canAcquireKinship unbaptized"
  using assms by blast

lemma different_kinds_of_union_prevent_transmission_only_on_the_assumption_that_every_cause_shares_its_effects_genus:
  fixes bodilyUnion spiritualTie :: "'e"
    and genus :: "'e \<Rightarrow> nat"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "genus bodilyUnion \<noteq> genus spiritualTie"
      "(\<forall> x y. causes x y \<longrightarrow> genus x = genus y)"
  shows "\<not> causes bodilyUnion spiritualTie"
  using assms by blast

lemma two_sponsors_sharing_one_rite_provide_a_counterexample_only_to_an_unrestricted_measure_of_closeness:
  fixes cosponsors spouses :: "'e"
    and jointParticipation :: "'e \<Rightarrow> nat"
    and derivedRelationship :: "'e \<Rightarrow> bool"
  assumes "jointParticipation spouses < jointParticipation cosponsors"
      "\<not> derivedRelationship cosponsors"
      "(\<forall> x y. jointParticipation x < jointParticipation y \<longrightarrow> derivedRelationship x \<longrightarrow> derivedRelationship y)"
  shows "\<not> derivedRelationship spouses"
  using assms by blast

lemma an_unbaptized_spouse_is_a_counterexample_to_automatic_transmission_without_a_capacity_condition:
  fixes wife :: "'e"
    and marriedToSponsor receivesTie :: "'e \<Rightarrow> bool"
  assumes "marriedToSponsor wife \<and> \<not> receivesTie wife"
  shows "\<not> ((\<forall> x. marriedToSponsor x \<longrightarrow> receivesTie x))"
  using assms by blast

lemma exclusion_of_two_grounds_for_one_persons_spiritual_parenthood_would_prevent_joint_sponsorship:
  fixes wife :: "'e"
    and directlySponsors hasSpousalGround :: "'e \<Rightarrow> bool"
  assumes "directlySponsors wife"
      "(\<forall> x. directlySponsors x \<longrightarrow> \<not> hasSpousalGround x)"
  shows "\<not> hasSpousalGround wife"
  using assms by blast

lemma a_bodily_analogy_supports_spousal_transmission_only_if_the_source_treats_the_relevant_spiritual_goods_as_at_least_as_communicable:
  fixes bodily spiritual :: "'e"
    and canBeCommunicated :: "'e \<Rightarrow> bool"
    and communicability :: "'e \<Rightarrow> nat"
  assumes "canBeCommunicated bodily"
      "communicability bodily \<le> communicability spiritual"
      "(\<forall> x y. communicability x \<le> communicability y \<longrightarrow> canBeCommunicated x \<longrightarrow> canBeCommunicated y)"
  shows "canBeCommunicated spiritual"
  using assms by blast

datatype source_of_coparenthood = ThirdPartyActsForChild bool | HusbandActsAsSponsor bool
fun spiritual_tie_of_wife :: "bool \<Rightarrow> source_of_coparenthood \<Rightarrow> bool" where
 "spiritual_tie_of_wife wifeBaptized (ThirdPartyActsForChild isMother) = (wifeBaptized \<and> isMother)" |
 "spiritual_tie_of_wife wifeBaptized (HusbandActsAsSponsor coupleUnited) = (wifeBaptized \<and> coupleUnited)"
lemma direct_parental_participation_and_transmission_after_ones_own_sponsorship_require_different_facts:
 "spiritual_tie_of_wife True (ThirdPartyActsForChild True) \<and>
  \<not> spiritual_tie_of_wife True (ThirdPartyActsForChild False) \<and>
  spiritual_tie_of_wife True (HusbandActsAsSponsor True) \<and>
  \<not> spiritual_tie_of_wife True (HusbandActsAsSponsor False) \<and>
  (\<forall>route. \<not> spiritual_tie_of_wife False route)"
 by (simp; metis source_of_coparenthood.exhaust spiritual_tie_of_wife.simps)

lemma nonidentity_of_two_things_is_consistent_with_a_causal_relation_between_them:
  fixes first second :: "'e"
    and kind :: "'e \<Rightarrow> nat"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "kind first \<noteq> kind second"
      "causes first second"
  shows "first \<noteq> second \<and> causes first second"
  using assms by auto

lemma one_sponsor_suffices_in_the_office_even_when_two_are_present_and_so_their_joint_presence_need_not_establish_mutual_kinship:
  fixes first second :: "'e"
    and sponsors :: "'e \<Rightarrow> bool"
    and coSponsorsAreKin :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sponsors first \<and> sponsors second"
      "\<not> coSponsorsAreKin first second"
  shows "\<not> ((\<forall> x y. sponsors x \<longrightarrow> sponsors y \<longrightarrow> coSponsorsAreKin x y))"
  using assms by blast

lemma the_spouses_absence_of_baptism_blocks_the_derived_tie_at_the_capacity_requirement:
  fixes spouse :: "'e"
    and baptized acquiresDerivedTie :: "'e \<Rightarrow> bool"
  assumes "\<not> baptized spouse"
      "(\<forall> x. acquiresDerivedTie x \<longrightarrow> baptized x)"
  shows "\<not> acquiresDerivedTie spouse"
  using assms by blast

lemma two_distinct_grounds_can_pick_out_one_spiritual_mother_of_the_same_child:
  fixes wife :: "'e"
    and act marriage :: "'f"
    and motherBy :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "motherBy act wife"
      "motherBy marriage wife"
      "act \<noteq> marriage"
  shows "(\<exists> x y. x \<noteq> y \<and> motherBy x wife \<and> motherBy y wife)"
  using assms by blast

lemma a_transfer_to_a_child_would_require_numerical_degrees_only_if_every_new_bodily_generation_increased_the_degree_of_every_kind_of_kinship:
  fixes child :: "'e"
    and inheritedRelationship increasesSpiritualDegree :: "'e \<Rightarrow> bool"
  assumes "\<not> increasesSpiritualDegree child"
      "(\<forall> x. inheritedRelationship x \<longrightarrow> increasesSpiritualDegree x)"
  shows "\<not> inheritedRelationship child"
  using assms by blast

lemma equal_canonical_degree_between_father_and_child_and_between_siblings_does_not_force_a_common_spiritual_result_without_a_degree_only_rule:
  fixes child brother :: "'e"
    and degree :: "'e \<Rightarrow> nat"
    and receivesRelationship :: "'e \<Rightarrow> bool"
  assumes "degree child = degree brother"
      "\<not> receivesRelationship brother"
      "(\<forall> x y. degree x = degree y \<longrightarrow> receivesRelationship x \<longrightarrow> receivesRelationship y)"
  shows "\<not> receivesRelationship child"
  using assms by blast

lemma lombards_listing_of_spiritual_and_bodily_children_of_one_parent_gives_a_case_of_spiritual_fraternity:
  fixes parent first second :: "'e"
    and spiritualChild bodilyChild spiritualSiblings :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "spiritualChild parent first"
      "bodilyChild parent second"
      "(\<forall> p x y. spiritualChild p x \<longrightarrow> bodilyChild p y \<longrightarrow> spiritualSiblings x y)"
  shows "spiritualSiblings first second"
  using assms by blast

datatype spiritual_relation_pattern = SpiritualParenthood | Coparenthood | SpiritualFraternity
fun endpoints_of_spiritual_relation :: "'p \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> spiritual_relation_pattern \<Rightarrow> ('p \<times> 'p)" where
 "endpoints_of_spiritual_relation sponsor recipient natParent sponsorsChild SpiritualParenthood = (sponsor, recipient)" |
 "endpoints_of_spiritual_relation sponsor recipient natParent sponsorsChild Coparenthood = (sponsor, natParent)" |
 "endpoints_of_spiritual_relation sponsor recipient natParent sponsorsChild SpiritualFraternity = (recipient, sponsorsChild)"
lemma spiritual_parenthood_coparenthood_and_fraternity_distinguish_three_pairs_around_one_child:
 assumes "recipient \<noteq> natParent" "sponsor \<noteq> recipient"
 shows "let pair = endpoints_of_spiritual_relation sponsor recipient natParent sponsorsChild in
  pair SpiritualParenthood \<noteq> pair Coparenthood \<and> pair Coparenthood \<noteq> pair SpiritualFraternity \<and>
  pair SpiritualParenthood \<noteq> pair SpiritualFraternity"
 using assms by (simp add: Let_def)

lemma different_spiritual_roles_can_arise_from_the_same_sponsors_relation_without_forming_a_numerical_ladder_of_spiritual_degrees:
  fixes sponsor child :: "'e"
    and actsAsSpiritualParent relatedAsSpiritualSibling :: "'e \<Rightarrow> bool"
  assumes "actsAsSpiritualParent sponsor \<and> relatedAsSpiritualSibling child"
      "\<not> actsAsSpiritualParent child"
  shows "((\<exists> x. relatedAsSpiritualSibling x \<and> \<not> actsAsSpiritualParent x)) \<and> actsAsSpiritualParent sponsor"
  using assms by blast

lemma belonging_to_a_parent_as_offspring_gives_a_direction_of_transfer_that_a_brother_as_such_does_not_share:
  fixes child brother :: "'e"
    and proceedsAsOffspring receivesThroughParent :: "'e \<Rightarrow> bool"
  assumes "proceedsAsOffspring child \<and> \<not> proceedsAsOffspring brother"
      "(\<forall> x. receivesThroughParent x \<longleftrightarrow> proceedsAsOffspring x)"
  shows "receivesThroughParent child \<and> \<not> receivesThroughParent brother"
  using assms by blast

end
