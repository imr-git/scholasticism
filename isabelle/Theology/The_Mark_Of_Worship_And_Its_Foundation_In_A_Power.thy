theory The_Mark_Of_Worship_And_Its_Foundation_In_A_Power
  imports Sacramental_Power_From_The_Passion_And_The_Faith_Of_The_Fathers
begin

lemma the_divine_knowledge_of_those_who_are_his_supplies_an_extrinsic_distinction_without_a_mark_in_the_recipient:
  fixes disciple :: "'p"
    and eternallyKnown requiresMarkForKnowledge :: "'p \<Rightarrow> bool"
  assumes "eternallyKnown disciple"
    "\<forall> p. eternallyKnown p \<longrightarrow> \<not> requiresMarkForKnowledge p"
  shows "\<not> requiresMarkForKnowledge disciple"
  using assms by blast

lemma the_object_of_predestination_and_the_object_of_sacramental_appointment_can_be_distinguished_by_their_ends:
  fixes predestination character :: "'d"
    and glory worship :: "'e"
    and directs :: "'d \<Rightarrow> 'e"
  assumes "directs predestination = glory"
    "directs character = worship"
    "glory \<noteq> worship"
  shows "predestination \<noteq> character"
  using assms by metis

lemma the_sensible_definition_of_a_sign_would_exclude_an_inward_quality_from_that_specific_mode_of_signifying:
  fixes inward :: "'e"
    and presentsAppearance sensibleSign :: "'e \<Rightarrow> bool"
  assumes "\<not> presentsAppearance inward"
    "\<forall> x. sensibleSign x \<longrightarrow> presentsAppearance x"
  shows "\<not> sensibleSign inward"
  using assms by blast

lemma a_sensible_washing_can_make_an_inward_character_knowable_without_that_character_becoming_visible:
  fixes disciple :: "'p"
    and witnessedWashing knowsMarked directlySeesMark :: "'p \<Rightarrow> bool"
  assumes "witnessedWashing disciple"
    "\<forall> p. witnessedWashing p \<longrightarrow> knowsMarked p"
    "\<not> directlySeesMark disciple"
  shows "knowsMarked disciple \<and> \<not> (\<forall> p. knowsMarked p \<longrightarrow> directlySeesMark p)"
  using assms by blast

lemma the_common_function_of_distinguishing_a_people_would_transfer_absence_of_character_only_if_that_function_fixed_the_mode:
  fixes old newRite :: "'r"
    and distinguishes imprints :: "'r \<Rightarrow> bool"
  assumes "distinguishes old \<and> distinguishes newRite"
    "\<not> imprints old"
    "\<forall> x y. distinguishes x \<longrightarrow> distinguishes y \<longrightarrow> (imprints x \<longleftrightarrow> imprints y)"
  shows "\<not> imprints newRite"
  using assms by blast

lemma an_earlier_bodily_seal_can_profess_faith_without_the_instrumental_efficacy_assigned_to_the_later_rite:
  fixes old :: "'r"
    and anticipates derivesFromAccomplished professes bodilySeal :: "'r \<Rightarrow> bool"
  assumes "anticipates old"
    "\<forall> r. anticipates r \<longrightarrow> \<not> derivesFromAccomplished r"
    "\<forall> r. anticipates r \<longrightarrow> professes r"
    "bodilySeal old"
  shows "bodilySeal old \<and> professes old \<and> \<not> derivesFromAccomplished old"
proof -
  have old: "professes old \<and> \<not> derivesFromAccomplished old" by (rule the_future_passion_can_be_present_to_faith_before_an_exterior_instrument_can_draw_on_its_accomplishment[where earlier=old and signifiesFuture=anticipates and drawsOnAccomplished=derivesFromAccomplished and professesFaith=professes, OF assms(1-3)])
  from old assms(4) show ?thesis by blast
qed

lemma pauls_anointing_sealing_and_pledge_locate_the_signation_in_the_believer:
  fixes recipient :: "'p"
    and sealedByGod givenPledge inwardSignation :: "'p \<Rightarrow> bool"
  assumes "sealedByGod recipient \<and> givenPledge recipient"
    "\<forall> p. sealedByGod p \<longrightarrow> givenPledge p \<longrightarrow> inwardSignation p"
  shows "\<exists> p. givenPledge p \<and> inwardSignation p"
  using assms by blast

lemma a_bodily_figure_classified_in_the_fourth_species_of_quality_would_be_excluded_from_the_second:
  fixes mark :: "'e"
    and bodilyFigure fourth second :: "'e \<Rightarrow> bool"
  assumes "bodilyFigure mark"
    "\<forall> x. bodilyFigure x \<longrightarrow> fourth x"
    "\<forall> x. fourth x \<longrightarrow> \<not> second x"
  shows "\<not> second mark"
  using assms by blast

lemma metaphorical_configuration_cannot_supply_the_quantity_required_for_the_fourth_species_of_quality:
  fixes mark :: "'e"
    and figurative bounded fourth :: "'e \<Rightarrow> bool"
  assumes "figurative mark"
    "\<not> bounded mark"
    "\<forall> x. fourth x \<longrightarrow> bounded x"
  shows "figurative mark \<and> \<not> fourth mark"
  using assms by blast

lemma a_literal_classification_of_dionysian_light_as_sensible_light_would_place_it_in_the_third_species:
  fixes mark :: "'e"
    and sensibleLight third second :: "'e \<Rightarrow> bool"
  assumes "sensibleLight mark"
    "\<forall> x. sensibleLight x \<longrightarrow> third x"
    "\<forall> x. third x \<longrightarrow> \<not> second x"
  shows "\<not> second mark"
  using assms by blast

lemma the_spiritual_light_of_participation_fails_the_sensibility_condition_for_the_third_species_of_quality:
  fixes mark :: "'e"
    and illuminated sensible third :: "'e \<Rightarrow> bool"
  assumes "illuminated mark"
    "\<not> sensible mark"
    "\<forall> x. third x \<longrightarrow> sensible x"
  shows "illuminated mark \<and> \<not> third mark"
  using assms by blast

lemma defining_character_by_a_sign_implies_pure_relation_only_if_the_predication_determines_its_entire_category:
  fixes mark :: "'e"
    and sign whollyRelative spiritualPower :: "'e \<Rightarrow> bool"
  assumes "sign mark"
    "\<forall> e. sign e \<longrightarrow> whollyRelative e"
    "\<forall> e. whollyRelative e \<longrightarrow> \<not> spiritualPower e"
  shows "\<not> spiritualPower mark"
  using assms by blast

lemma a_relation_grounded_in_the_souls_essence_alone_would_be_common_to_every_soul:
  fixes unmarked :: "'p"
    and foundationalEssence addedFoundation :: "bool"
    and bearsCharacter :: "'p \<Rightarrow> bool"
  assumes "\<not> bearsCharacter unmarked"
    "foundationalEssence \<longrightarrow> (\<forall> p. bearsCharacter p)"
    "foundationalEssence \<or> addedFoundation"
  shows "\<not> foundationalEssence \<and> addedFoundation"
  using assms by blast

lemma opposing_cause_and_effect_under_one_unchanging_respect_produces_the_objection_to_a_sign_being_a_principle:
  fixes mark :: "'e"
    and received principle :: "'e \<Rightarrow> bool"
  assumes "received mark"
    "\<forall> e. received e \<longrightarrow> \<not> principle e"
  shows "\<not> principle mark"
  using assms by blast

lemma an_impressed_character_can_be_an_effect_of_the_exterior_rite_and_a_principle_of_a_later_act:
  fixes rite mark worship :: "'e"
    and impresses disposes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "impresses rite mark"
    "disposes mark worship"
  shows "(\<exists> x. impresses rite x \<and> disposes x worship) \<and> \<not> (\<forall> x. impresses rite x \<longrightarrow> \<not> disposes x worship)"
  using assms by blast

lemma persistence_and_susceptibility_to_good_and_bad_use_eliminate_passion_and_moral_habit_from_the_threefold_division:
  fixes mark :: "'e"
    and passion power habit passesQuickly permitsBoth :: "'e \<Rightarrow> bool"
  assumes "passion mark \<or> power mark \<or> habit mark"
    "\<not> passesQuickly mark"
    "\<forall> x. passion x \<longrightarrow> passesQuickly x"
    "permitsBoth mark"
    "\<forall> x. habit x \<longrightarrow> \<not> permitsBoth x"
  shows "power mark"
  using assms by blast

lemma instrumental_reduction_to_the_category_of_power_does_not_require_direct_membership_in_the_same_category:
  fixes mark :: "'e"
    and powerKind :: "'g"
    and referred properlyIn :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "referred mark powerKind"
    "\<not> properlyIn mark powerKind"
  shows "\<not> (\<forall> x g. referred x g \<longrightarrow> properlyIn x g)"
  by (rule the_reduction_of_alteration_to_quality_distinguishes_referred_membership_from_proper_membership_in_a_genus[where alteration=mark and quality=powerKind and referred=referred and properlyIn=properlyIn, OF assms(1,2)])

lemma the_spirits_sealing_in_ephesians_does_not_by_itself_exclude_an_attribution_to_the_son:
  fixes mark :: "'e"
    and attributedSpirit attributedChrist :: "'e \<Rightarrow> bool"
  assumes "attributedSpirit mark"
    "\<forall> x. attributedSpirit x \<longrightarrow> \<not> attributedChrist x"
  shows "\<not> attributedChrist mark"
  using assms by blast

lemma a_gift_attributed_to_the_spirit_as_love_can_have_the_common_divine_giver_and_be_ordered_to_glory:
  fixes grace :: "'e"
    and divineGift originatesInLove appropriatedSpirit ordersToGlory :: "'e \<Rightarrow> bool"
  assumes "divineGift grace \<and> ordersToGlory grace"
    "\<forall> x. divineGift x \<longrightarrow> originatesInLove x"
    "\<forall> x. originatesInLove x \<longrightarrow> appropriatedSpirit x"
  shows "(divineGift grace \<and> appropriatedSpirit grace) \<and> ordersToGlory grace"
  using assms by blast

lemma the_common_trinitarian_source_of_grace_would_control_every_attribution_of_the_mark_if_its_referent_exhausted_its_relations:
  fixes mark :: "'e"
    and signifiesCommonGrace specialAttribution :: "'e \<Rightarrow> bool"
  assumes "signifiesCommonGrace mark"
    "\<forall> x. signifiesCommonGrace x \<longrightarrow> \<not> specialAttribution x"
  shows "\<not> specialAttribution mark"
  using assms by blast

lemma the_authority_of_christian_worship_and_the_grace_signified_support_two_relations_of_one_sacramental_character:
  fixes believer :: "'p"
    and hasCharacter deputed participates signifiesGrace :: "'p \<Rightarrow> bool"
  assumes "hasCharacter believer"
    "\<forall> p. hasCharacter p \<longrightarrow> deputed p"
    "\<forall> p. deputed p \<longrightarrow> participates p"
    "signifiesGrace believer"
  shows "signifiesGrace believer \<and> participates believer"
proof -
  have head: "participates believer" by (rule participation_in_christian_worship_points_to_the_priesthood_of_its_head[where believer=believer and hasCharacter=hasCharacter and deputedToChristianCult=deputed and participatesInChristsPriesthood=participates, OF assms(1-3)])
  from head assms(4) show ?thesis by blast
qed

lemma augustines_distinction_of_the_children_of_the_kingdom_concerns_the_end_for_which_charity_is_decisive:
  fixes distinguishedByPresentMark destinedKingdom hasCharity :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. destinedKingdom p \<longrightarrow> hasCharity p"
    "\<forall> p. distinguishedByPresentMark p \<longrightarrow> destinedKingdom p"
  shows "\<forall> p. distinguishedByPresentMark p \<longrightarrow> hasCharity p"
  using assms by blast

lemma the_ends_of_present_profession_and_final_life_admit_different_distinguishing_criteria:
  fixes person :: "'p"
    and marked possessesCharity ordersToWorship :: "'p \<Rightarrow> bool"
  assumes "marked person"
    "\<not> possessesCharity person"
    "\<forall> p. marked p \<longrightarrow> ordersToWorship p"
  shows "ordersToWorship person \<and> \<not> (\<forall> p. marked p \<longrightarrow> possessesCharity p)"
  using assms by blast

lemma the_eternal_character_named_by_the_definition_can_be_identified_through_the_title_in_hebrews:
  fixes eternalCharacter christ soul :: "'e"
    and imprints :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "imprints eternalCharacter soul"
    "eternalCharacter = christ"
  shows "imprints christ soul"
  using assms by metis

end
