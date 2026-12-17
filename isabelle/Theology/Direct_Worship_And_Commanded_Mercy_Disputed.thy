theory Direct_Worship_And_Commanded_Mercy_Disputed
  imports When_An_Omission_Occurs_And_How_Contrariety_Differs_Disputed
begin

lemma the_visit_to_a_widow_identifies_a_human_recipient_in_the_work_james_describes_as_religion:
  fixes namedAsReligious servesANeighbor :: "'a \<Rightarrow> bool"
    and visit :: "'a"
  assumes "namedAsReligious visit"
    "servesANeighbor visit"
  shows "\<not> (\<forall> a. namedAsReligious a \<longrightarrow> \<not> servesANeighbor a)"
  using assms by blast

lemma augustines_report_about_latin_usage_supplies_an_extended_use_for_duties_to_kin:
  fixes usesWordForReligion concernsOnlyDivineWorship :: "'u \<Rightarrow> bool"
    and kinshipUsage :: "'u"
  assumes "usesWordForReligion kinshipUsage"
    "\<not> concernsOnlyDivineWorship kinshipUsage"
  shows "\<not> (\<forall> u. usesWordForReligion u \<longrightarrow> concernsOnlyDivineWorship u)"
  using assms by blast

lemma the_command_in_galatians_supplies_an_instance_of_service_to_another_person:
  fixes serves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and disciple neighbor god :: "'p"
  assumes "serves disciple neighbor"
    "neighbor \<noteq> god"
  shows "\<exists> p. serves disciple p \<and> p \<noteq> god"
  using assms by blast

lemma catos_precept_to_honor_parents_exhibits_a_second_usage_of_the_verb_for_worship:
  fixes calledColere :: "'p \<Rightarrow> bool"
    and parent god :: "'p"
  assumes "calledColere parent"
    "parent \<noteq> god"
  shows "\<not> (\<forall> p. calledColere p \<longrightarrow> p = god)"
  using assms by blast

lemma the_special_title_religious_is_narrower_than_subjection_to_god_in_the_state_of_salvation:
  fixes subjectToGod holdsSpecialTitle :: "'p \<Rightarrow> bool"
    and layWorshipper :: "'p"
  assumes "subjectToGod layWorshipper"
    "\<not> holdsSpecialTitle layWorshipper"
  shows "\<not> (\<forall> p. subjectToGod p \<longrightarrow> holdsSpecialTitle p)"
  using assms by blast

lemma ciceros_definition_places_the_ceremonial_service_in_relation_to_divine_nature:
  fixes isReligiousObservance :: "'a \<Rightarrow> bool"
    and recipient :: "'a \<Rightarrow> 'p"
    and divineNature :: "'p \<Rightarrow> bool"
    and rite :: "'a"
  assumes "isReligiousObservance rite"
    "\<forall> a. isReligiousObservance a \<longrightarrow> divineNature (recipient a)"
  shows "\<exists> p. p = recipient rite \<and> divineNature p"
  using assms by blast

lemma the_visit_in_james_can_be_elicited_by_mercy_and_directed_by_religion_in_one_and_the_same_act:
  fixes succorsAfflicted referredToDivineReverence elicitedByMercy commandedByReligion :: "'a \<Rightarrow> bool"
    and visit :: "'a"
  assumes "succorsAfflicted visit"
    "referredToDivineReverence visit"
    "\<forall> a. succorsAfflicted a \<longrightarrow> elicitedByMercy a"
    "\<forall> a. referredToDivineReverence a \<longrightarrow> commandedByReligion a"
  shows "\<exists> a. elicitedByMercy a \<and> commandedByReligion a"
  using assms by blast

lemma the_extended_use_for_kin_is_compatible_with_a_strict_usage_reserved_for_divine_worship:
  fixes extendedUse strictUse concernsDivineWorship :: "'u \<Rightarrow> bool"
    and kinship :: "'u"
  assumes "extendedUse kinship"
    "\<not> concernsDivineWorship kinship"
    "\<forall> u. strictUse u \<longrightarrow> concernsDivineWorship u"
  shows "extendedUse kinship \<and> \<not> strictUse kinship"
  using assms by blast

lemma the_creator_and_supreme_ruler_is_owed_service_under_a_distinctive_description:
  fixes creator supremeRuler peculiarLordship dueLatria :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "creator god"
    "supremeRuler god"
    "\<forall> p. creator p \<longrightarrow> supremeRuler p \<longrightarrow> peculiarLordship p"
    "\<forall> p. peculiarLordship p \<longrightarrow> dueLatria p"
  shows "dueLatria god"
  using assms by blast

lemma the_wider_uses_of_colere_do_not_assign_to_a_field_the_honor_owed_to_a_first_principle:
  fixes calledCultivated firstPrinciple specialDivineHonor :: "'p \<Rightarrow> bool"
    and field :: "'p"
  assumes "calledCultivated field"
    "\<not> firstPrinciple field"
    "\<forall> p. specialDivineHonor p \<longrightarrow> firstPrinciple p"
  shows "calledCultivated field \<and> \<not> specialDivineHonor field"
  using assms by blast

lemma dedicating_a_whole_life_to_contemplation_is_stronger_than_performing_a_contemplative_act:
  fixes contemplates wholeLifeDedicated hasSpecialName :: "'p \<Rightarrow> bool"
    and occasional :: "'p"
  assumes "contemplates occasional"
    "\<not> wholeLifeDedicated occasional"
    "\<forall> p. hasSpecialName p \<longrightarrow> wholeLifeDedicated p"
  shows "contemplates occasional \<and> \<not> hasSpecialName occasional"
  using assms by blast

lemma the_objection_from_the_gift_of_fear_identifies_dispositions_only_by_a_shared_reference_to_reverence:
  fixes concernsReverence :: "'d \<Rightarrow> bool"
    and religion giftOfFear :: "'d"
  assumes "concernsReverence religion"
    "\<forall> d. concernsReverence d \<longrightarrow> d = giftOfFear"
  shows "religion = giftOfFear"
  using assms by blast

lemma the_servitude_objection_depends_on_excluding_what_is_owed_from_the_scope_of_choice:
  fixes obligatoryService voluntary virtuous :: "'a \<Rightarrow> bool"
    and worship :: "'a"
  assumes "obligatoryService worship"
    "\<forall> a. obligatoryService a \<longrightarrow> \<not> voluntary a"
    "\<forall> a. virtuous a \<longrightarrow> voluntary a"
  shows "\<not> virtuous worship"
  using assms by blast

lemma the_ceremonial_objection_transfers_a_condition_on_the_general_precept_to_each_determinate_rite:
  fixes naturallyDetermined actOfVirtue :: "'a \<Rightarrow> bool"
    and rite :: "'a"
  assumes "\<not> naturallyDetermined rite"
    "\<forall> a. actOfVirtue a \<longrightarrow> naturallyDetermined a"
  shows "\<not> actOfVirtue rite"
  using assms by blast

lemma the_preceding_classification_lists_religion_among_the_virtues_related_to_justice:
  fixes alliedToJustice virtue :: "'d \<Rightarrow> bool"
    and religion :: "'d"
  assumes "alliedToJustice religion"
    "\<forall> d. alliedToJustice d \<longrightarrow> virtue d"
  shows "virtue religion"
  using assms by blast

lemma an_act_done_for_reverence_and_the_reverence_itself_can_stand_in_a_means_to_end_relation:
  fixes forSakeOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and actOfFear :: "'a \<Rightarrow> bool"
    and worship reverence :: "'a"
  assumes "forSakeOf worship reverence"
    "actOfFear reverence"
    "worship \<noteq> reverence"
  shows "\<exists> a. forSakeOf worship a \<and> actOfFear a \<and> worship \<noteq> a"
  using assms by blast

lemma a_duty_voluntarily_fulfilled_provides_a_counterexample_to_necessity_as_a_bar_to_free_service:
  fixes obligatory voluntary :: "'a \<Rightarrow> bool"
    and freelyOfferedService :: "'a"
  assumes "obligatory freelyOfferedService"
    "voluntary freelyOfferedService"
  shows "\<not> (\<forall> a. obligatory a \<longrightarrow> \<not> voluntary a)"
  using assms by blast

lemma a_general_duty_of_reverence_can_admit_a_choice_between_different_instituted_forms:
  fixes fitsGeneralPrecept :: "'r \<Rightarrow> bool"
    and riteOne riteTwo :: "'r"
  assumes "fitsGeneralPrecept riteOne"
    "fitsGeneralPrecept riteTwo"
    "riteOne \<noteq> riteTwo"
  shows "\<not> (\<forall> r s. fitsGeneralPrecept r \<longrightarrow> fitsGeneralPrecept s \<longrightarrow> r = s)"
  using assms by blast

end
