theory Aquinas_SupplementWhoReceivesBridalGifts
  imports Aquinas_SupplementEndowmentsAndActsOfBeatitude Aquinas_TertiaConception Head_And_Members
begin

lemma conformity_to_christ_would_transfer_the_bridal_title_only_if_it_preserved_the_manner_of_possession:
  fixes christ saint :: "'person"
    and possessesDowry :: "'person \<Rightarrow> bool"
    and conforms :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "possessesDowry saint"
    "conforms saint christ"
    "\<forall> x y. conforms x y \<longrightarrow> possessesDowry x \<longrightarrow> possessesDowry y"
  shows "possessesDowry christ"
  using assms(1,2) assms(3)[rule_format, where x=saint and y=christ] by blast

lemma the_marriage_metaphor_for_the_hypostatic_union_yields_a_dowry_only_if_it_includes_the_bridal_role:
  fixes union brideRole endowed :: "bool"
  assumes "union"
    "union \<longrightarrow> brideRole"
    "brideRole \<longrightarrow> endowed"
  shows "endowed"
  using assms by auto

lemma the_voice_of_the_bride_implies_bridehood_of_the_speaker_only_on_an_unrestricted_rule_of_predication:
  fixes christ :: "'person"
    and speaksAsBride bride endowed :: "'person \<Rightarrow> bool"
  assumes "speaksAsBride christ"
    "\<forall> p. speaksAsBride p \<longrightarrow> bride p"
    "\<forall> p. bride p \<longrightarrow> endowed p"
  shows "endowed christ"
  using assms by auto

lemma including_christ_among_members_supports_the_dowry_only_if_member_is_used_with_the_same_scope:
  fixes christ :: "'person"
    and member bridalMember endowed :: "'person \<Rightarrow> bool"
  assumes "member christ"
    "\<forall> p. member p \<longrightarrow> bridalMember p"
    "\<forall> p. bridalMember p \<longrightarrow> endowed p"
  shows "endowed christ"
  using assms by auto

lemma possessing_vision_enjoyment_and_delight_confers_the_name_only_if_the_underlying_perfections_suffice:
  fixes christ :: "'person"
    and sees enjoys delights dowered :: "'person \<Rightarrow> bool"
  assumes "sees christ \<and> enjoys christ \<and> delights christ"
    "\<forall> p. sees p \<longrightarrow> enjoys p \<longrightarrow> delights p \<longrightarrow> dowered p"
  shows "dowered christ"
  using assms by auto

lemma the_strict_bridal_title_requires_a_person_other_than_the_bridegroom:
  fixes groom subject :: "'person"
    and bridal :: "'person \<Rightarrow> bool"
  assumes "subject = groom"
    "\<forall> p. bridal p \<longrightarrow> p \<noteq> groom"
  shows "\<not> bridal subject"
  using assms by auto

lemma the_same_person_cannot_be_both_roles_under_an_exclusive_donor_recipient_rule:
  fixes christ :: "'person"
    and gives receives :: "'person \<Rightarrow> bool"
  assumes "gives christ"
    "\<forall> p. gives p \<longrightarrow> \<not> receives p"
  shows "\<not> receives christ"
  using assms by auto

lemma each_of_the_three_required_conditions_for_a_strict_dowry_fails_in_the_hypostatic_union_under_the_authors_criteria:
  fixes strict sameSpecies twoPersons formerlyApart :: "bool"
  assumes "strict \<longrightarrow> sameSpecies \<and> twoPersons \<and> formerlyApart"
    "\<not> sameSpecies"
    "\<not> twoPersons"
    "\<not> formerlyApart"
  shows "((strict \<longrightarrow> sameSpecies) \<and> \<not> sameSpecies) \<and> ((strict \<longrightarrow> twoPersons) \<and> \<not> twoPersons) \<and> ((strict \<longrightarrow> formerlyApart) \<and> \<not> formerlyApart) \<and> \<not> strict"
  using assms by auto

lemma the_earlier_proof_of_immediate_personal_assumption_rules_out_the_previous_independent_bride_supposed_by_this_analogy:
  fixes first :: "'kind"
    and assumed independent :: "'kind \<Rightarrow> bool"
    and proposedBride :: "bool"
  assumes "assumed first"
    "\<forall> t. assumed t \<longrightarrow> \<not> independent t"
    "proposedBride \<longrightarrow> independent first"
  shows "\<not> proposedBride"
  using the_assumed_humanity_does_not_begin_as_an_independent_preexisting_person[where firstInstant=first and personalAssumption=assumed and independentHypostasis=independent, OF assms(1,2)] assms(3) by blast

lemma the_same_perfection_can_belong_to_two_subjects_under_different_titles:
  fixes saint christ :: "'person"
    and perfection bridalGift :: "'person \<Rightarrow> bool"
  assumes "perfection saint \<and> perfection christ"
    "bridalGift saint \<and> \<not> bridalGift christ"
  shows "\<not> (\<forall> p. perfection p \<longrightarrow> bridalGift p) \<and> saint \<noteq> christ"
  using assms by auto

lemma a_figurative_bridal_act_can_be_present_without_the_personal_distinction_required_for_the_strict_role:
  fixes inseparable ordered twoPersons strict :: "bool"
  assumes "inseparable \<and> ordered"
    "\<not> twoPersons"
    "strict \<longrightarrow> twoPersons"
  shows "(inseparable \<and> ordered) \<and> \<not> strict"
  using assms by auto

lemma speaking_for_the_church_does_not_transfer_ownership_of_her_gift_to_the_one_who_speaks:
  fixes christ church :: "'person"
    and speaksFor :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and endowed :: "'person \<Rightarrow> bool"
  assumes "speaksFor christ church"
    "endowed church \<and> \<not> endowed christ"
  shows "(\<exists> p. speaksFor christ p \<and> endowed p) \<and> \<not> endowed christ"
  using assms by auto

lemma membership_in_the_community_counting_head_and_body_need_not_mean_membership_in_the_bridal_body_alone:
  fixes christ :: "'person"
    and wide bridal :: "'person \<Rightarrow> bool"
  assumes "wide christ \<and> \<not> bridal christ"
  shows "\<not> (\<forall> p. wide p \<longrightarrow> bridal p)"
  using assms by auto

lemma the_inference_from_possessing_an_endowed_perfection_to_possessing_it_as_dowry_changes_the_respect_of_predication:
  fixes saint christ :: "'person"
    and perfection bridalGift :: "'person \<Rightarrow> bool"
  assumes "perfection saint \<and> perfection christ"
    "bridalGift saint \<and> \<not> bridalGift christ"
  shows "\<not> (\<forall> p. perfection p \<longrightarrow> bridalGift p)"
  using the_same_perfection_can_belong_to_two_subjects_under_different_titles[where saint=saint and christ=christ and perfection=perfection and bridalGift=bridalGift, OF assms] by blast

lemma a_single_ecclesial_community_gives_the_dowry_to_angels_only_if_all_members_are_members_in_the_bridal_respect:
  fixes angel :: "'person"
    and ecclesial bridal endowed :: "'person \<Rightarrow> bool"
  assumes "ecclesial angel"
    "\<forall> p. ecclesial p \<longrightarrow> bridal p"
    "\<forall> p. bridal p \<longrightarrow> endowed p"
  shows "endowed angel"
  using assms by auto

lemma calling_union_with_the_angels_a_wedding_implies_a_strict_bridal_gift_only_on_a_strict_reading_of_the_image:
  fixes angelicUnion wedding strictEndowment :: "bool"
  assumes "angelicUnion"
    "angelicUnion \<longrightarrow> wedding"
    "wedding \<longrightarrow> strictEndowment"
  shows "strictEndowment"
  using assms by auto

lemma a_measure_of_union_alone_would_carry_the_bridal_gift_to_angels_if_it_were_the_sole_rule:
  fixes human angel :: "'person"
    and union :: "'person \<Rightarrow> nat"
    and endowed :: "'person \<Rightarrow> bool"
  assumes "endowed human"
    "union human \<le> union angel"
    "\<forall> p q. union p \<le> union q \<longrightarrow> endowed p \<longrightarrow> endowed q"
  shows "endowed angel"
  using assms(1,2) assms(3)[rule_format, where p=human and q=angel] by blast

lemma the_angelic_comparison_in_one_respect_would_control_the_marital_image_only_if_this_respect_were_decisive:
  fixes human angel :: "'person"
    and spiritRank nuptialRank :: "'person \<Rightarrow> nat"
  assumes "spiritRank human < spiritRank angel"
    "\<forall> p q. spiritRank p < spiritRank q \<longrightarrow> nuptialRank p < nuptialRank q"
  shows "nuptialRank human < nuptialRank angel"
  using assms by blast

lemma headship_transfers_to_a_marital_relation_only_if_their_respects_of_similarity_are_nested:
  fixes angel :: "'person"
    and underHead fitsBride :: "'person \<Rightarrow> bool"
  assumes "underHead angel"
    "\<forall> p. underHead p \<longrightarrow> fitsBride p"
  shows "fitsBride angel"
  using assms by auto

lemma distinguishing_the_companions_of_the_groom_from_the_bride_can_exclude_their_strict_dowry:
  fixes angel :: "'person"
    and companion bride dowered :: "'person \<Rightarrow> bool"
  assumes "companion angel"
    "\<forall> p. companion p \<longrightarrow> \<not> bride p"
    "\<forall> p. dowered p \<longrightarrow> bride p"
  shows "\<not> dowered angel"
  using assms by auto

lemma an_unchanged_angelic_union_lacks_the_new_relation_required_by_the_incarnational_reading_of_the_wedding:
  fixes angelicBride newUnion :: "bool"
  assumes "\<not> newUnion"
    "angelicBride \<longrightarrow> newUnion"
  shows "\<not> angelicBride"
  using assms by auto

lemma a_missing_specific_likeness_limits_a_proper_metaphor_without_destroying_every_analogy:
  fixes angel :: "'person"
    and sharesGift sameSpecies broad strict :: "'person \<Rightarrow> bool"
  assumes "sharesGift angel \<and> \<not> sameSpecies angel"
    "\<forall> p. sharesGift p \<longrightarrow> broad p"
    "\<forall> p. strict p \<longrightarrow> sameSpecies p"
  shows "broad angel \<and> \<not> strict angel"
  using assms by auto

lemma sharing_ecclesial_unity_does_not_supply_identity_of_species_with_the_incarnate_groom:
  fixes angel :: "'person"
    and ecclesial sameSpecies :: "'person \<Rightarrow> bool"
  assumes "ecclesial angel \<and> \<not> sameSpecies angel"
  shows "\<not> (\<forall> p. ecclesial p \<longrightarrow> sameSpecies p)"
  using assms by auto

lemma a_broad_sense_of_espousal_allows_the_parallel_broad_sense_of_endowment:
  fixes union broadWedding broadGift :: "bool"
  assumes "union"
    "union \<longrightarrow> broadWedding"
    "broadWedding \<longrightarrow> broadGift"
  shows "broadGift"
  using assms by auto

lemma spiritual_union_is_compatible_with_lacking_one_of_the_stricter_criteria_for_spousal_union:
  fixes spiritual sameSpecies properBride :: "bool"
  assumes "spiritual \<and> \<not> sameSpecies"
    "properBride \<longrightarrow> sameSpecies"
  shows "spiritual \<and> \<not> properBride"
  using assms by auto

lemma similarity_in_spiritual_operation_cannot_establish_identity_of_species_with_divine_nature:
  fixes similar creatureDifference sameSpecies :: "bool"
  assumes "similar \<and> creatureDifference"
    "sameSpecies \<longrightarrow> \<not> creatureDifference"
  shows "similar \<and> \<not> sameSpecies"
  using assms by auto

lemma the_earlier_headship_argument_uses_common_fruition_and_membership_without_requiring_the_bridal_species_condition:
  fixes angel :: "'person"
    and human angelic :: "'person \<Rightarrow> bool"
    and endOf :: "'person \<Rightarrow> 'kind"
    and fruition :: "'kind"
    and member headed sameSpecies :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. human p \<or> angelic p \<longrightarrow> endOf p = fruition"
    "\<forall> p. endOf p = fruition \<longrightarrow> member p"
    "\<forall> p. member p \<longrightarrow> headed p"
    "angelic angel \<and> \<not> sameSpecies angel"
  shows "headed angel \<and> \<not> sameSpecies angel"
  using different_natures_can_share_one_end_and_head[where human=human and angel=angelic and end_of=endOf and fruition=fruition and member=member and headed=headed, OF assms(1)[rule_format] assms(2)[rule_format] assms(3)[rule_format]] assms(4) by blast

end
