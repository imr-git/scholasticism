theory The_Gift_Of_Firmness_And_The_Hunger_For_Justice_Disputed
  imports Moral_Gifts The_Strength_Of_An_Impediment_And_The_Measure_Of_Persistence_Disputed
begin

lemma the_distinction_of_gift_and_virtue_is_preserved_under_the_common_name_fortitude_by_distinguishing_their_movers:
  fixes mover :: "'h \<Rightarrow> 'p"
    and gift virtue :: "'h"
    and spirit reason :: "'p"
  assumes "mover gift = spirit"
    "mover virtue = reason"
    "spirit \<noteq> reason"
  shows "gift \<noteq> virtue"
  by (rule distinct_movers_explain_the_distinction_of_gifts[where gift=gift and virtue=virtue and spirit=spirit and reason=reason and mover=mover]) (use assms in auto)+

lemma gregorys_description_of_confidence_in_adversity_rules_out_that_earthly_act_where_there_is_no_adversity:
  fixes inAdversity confidenceAgainstAdversity hasGift :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "\<not> inAdversity blessed"
    "\<forall> p. confidenceAgainstAdversity p \<longrightarrow> inAdversity p"
    "\<forall> p. hasGift p \<longrightarrow> confidenceAgainstAdversity p"
  shows "\<not> hasGift blessed"
  using assms by blast

lemma augustines_separation_from_harmful_pleasures_yields_an_exclusive_place_under_temperance_only_if_one_act_has_a_single_formal_description:
  fixes restrainsPleasure arduousWork :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "restrainsPleasure act"
    "\<forall> a. restrainsPleasure a \<longrightarrow> \<not> arduousWork a"
  shows "\<not> arduousWork act"
  using assms by blast

lemma the_office_ascribed_to_fortitude_in_the_enumeration_of_isaiah_is_distinct_in_the_earlier_table_of_seven_gifts:
  assumes "gift_for office = FortitudeGift"
  shows "office = FirmnessInDanger"
  by (rule seven_gifts_have_distinct_offices[where x=office and y=FirmnessInDanger]) (simp add: assms)

lemma firmness_in_present_adversity_does_not_establish_that_every_temporal_danger_will_be_escaped:
  fixes steadfast escapesEveryTemporalLoss trustsUltimateEnd :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "steadfast witness"
    "\<not> escapesEveryTemporalLoss witness"
    "trustsUltimateEnd witness"
  shows "trustsUltimateEnd witness \<and> \<not> (\<forall> p. steadfast p \<longrightarrow> escapesEveryTemporalLoss p)"
  using assms by blast

lemma receptivity_to_the_spirit_can_remain_in_glory_without_an_earthly_adversity_to_overcome:
  fixes subjectToGod followsSpirit facesAdversity :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "subjectToGod blessed"
    "\<forall> p. subjectToGod p \<longrightarrow> followsSpirit p"
    "\<not> facesAdversity blessed"
  shows "followsSpirit blessed \<and> \<not> facesAdversity blessed"
  by (rule the_essence_of_a_gift_remains_in_glory[where blessed=blessed and subjectToGod=subjectToGod and followsSpirit=followsSpirit and earthlyMaterial=facesAdversity]) (use assms in auto)+

lemma the_gift_of_counsel_can_direct_the_choice_of_the_arduous_good_that_fortitude_executes:
  fixes divinelyGuided orderedByHigherRule betterDirected :: "'a \<Rightarrow> bool"
    and arduousWork :: "'a"
  assumes "divinelyGuided arduousWork"
    "\<forall> a. divinelyGuided a \<longrightarrow> orderedByHigherRule a"
    "\<forall> a. orderedByHigherRule a \<longrightarrow> betterDirected a"
  shows "betterDirected arduousWork"
  by (rule guidance_by_a_higher_rule_can_perfect_practical_reason[where act=arduousWork and divinelyGuided=divinelyGuided and orderedByHigherRule=orderedByHigherRule and betterDirected=betterDirected]) (use assms in auto)+

lemma an_affinity_between_piety_and_justice_does_not_force_the_same_correspondence_as_the_order_of_the_beatitudes: "\<exists>(by_object::bool \<Rightarrow> nat) (by_order::bool \<Rightarrow> nat). by_object False = by_object True \<and> by_order False \<noteq> by_order True"
  by (rule the_same_beatitude_by_object_and_different_beatitudes_by_order_are_jointly_possible)

lemma the_reference_of_desire_to_charity_excludes_fortitude_only_if_the_root_and_the_specific_gift_have_exclusive_offices:
  fixes desiresGood fromCharity pertainsToFortitude :: "'a \<Rightarrow> bool"
    and hunger :: "'a"
  assumes "desiresGood hunger"
    "\<forall> a. desiresGood a \<longrightarrow> fromCharity a"
    "\<forall> a. fromCharity a \<longrightarrow> \<not> pertainsToFortitude a"
  shows "\<not> pertainsToFortitude hunger"
  using assms by blast

lemma an_argument_from_the_absence_of_any_corresponding_fruit_requires_that_each_corresponding_beatitude_entail_such_a_fruit:
  fixes beatitudeFor :: "'b \<Rightarrow> 'g \<Rightarrow> bool"
    and fruitFor :: "'f \<Rightarrow> 'g \<Rightarrow> bool"
    and fortitude :: "'g"
  assumes "\<forall> b g. beatitudeFor b g \<longrightarrow> (\<exists> f. fruitFor f g)"
    "\<not> (\<exists> f. fruitFor f fortitude)"
  shows "\<not> (\<exists> b. beatitudeFor b fortitude)"
  using assms by blast

lemma augustines_fourth_beatitude_is_fitting_to_fortitude_through_the_arduous_desire_for_true_good:
  fixes hungersForJustice intenseDesire arduous :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "hungersForJustice desire"
    "\<forall> a. hungersForJustice a \<longrightarrow> intenseDesire a"
    "\<forall> a. intenseDesire a \<longrightarrow> arduous a"
  shows "arduous desire"
  by (rule hungering_for_justice_exemplifies_the_arduousness_associated_with_fortitude[where disposition=desire and hungersForJustice=hungersForJustice and desiresRightWorkIntensely=intenseDesire and arduous=arduous]) (use assms in auto)+

lemma justice_in_the_universal_sense_can_direct_a_work_proper_to_another_virtue_in_the_beatitudes_scope:
  fixes properTo :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and servesCommonGood underGeneralJustice :: "'a \<Rightarrow> bool"
    and work :: "'a"
    and virtue :: "'v"
  assumes "properTo work virtue"
    "servesCommonGood work"
    "\<forall> a. servesCommonGood a \<longrightarrow> underGeneralJustice a"
  shows "properTo work virtue \<and> underGeneralJustice work"
  by (rule legal_justice_can_direct_an_act_of_another_virtue_to_the_common_good[where act=work and virtue=virtue and properTo=properTo and servesCommonGood=servesCommonGood and legalJustice=underGeneralJustice]) (use assms in auto)+

lemma the_common_root_of_the_gifts_in_charity_permits_the_same_person_to_have_wisdom_and_fortitude:
  fixes hasGift :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and charity indwelling :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and wisdom fortitude :: "'g"
  assumes "hasGift person wisdom"
    "\<forall> p g. hasGift p g \<longrightarrow> charity p"
    "\<forall> p. charity p \<longrightarrow> indwelling p"
    "\<forall> p g. indwelling p \<longrightarrow> hasGift p g"
  shows "hasGift person fortitude"
proof -
  have all: "\<forall>g. hasGift person g" by (rule gifts_are_connected_through_charity[where a=person and g=wisdom and hasGift=hasGift and charity=charity and indwelling=indwelling, OF assms])
  from all[THEN spec, of fortitude] show ?thesis .
qed

lemma patience_and_longanimity_supply_two_corresponding_fruits_under_different_temporal_relations:
  fixes bearsPresentEvil waitsForGood corresponding :: "'f \<Rightarrow> bool"
    and patience longanimity :: "'f"
  assumes "bearsPresentEvil patience"
    "waitsForGood longanimity"
    "\<forall> f. bearsPresentEvil f \<longrightarrow> corresponding f"
    "\<forall> f. waitsForGood f \<longrightarrow> corresponding f"
  shows "corresponding patience \<and> corresponding longanimity"
  using assms by blast

end
