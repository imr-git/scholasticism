theory Initiation_Participation_And_Purification_Of_The_Worshipper
  imports Lombard_Remission_And_Power_Of_The_Keys_Arguments The_Sanctuary_Its_Signs_And_The_Sacred_Calendar
begin

lemma superficial_similarity_to_the_rite_on_carmel_excludes_circumcision_only_if_the_prohibition_tracks_the_shared_bodily_feature:
  fixes covenant carmel :: "'r"
    and bodilyMark forbidden :: "'r \<Rightarrow> bool"
  assumes "bodilyMark covenant \<and> bodilyMark carmel"
    "forbidden carmel"
    "\<forall> a b. bodilyMark a \<longrightarrow> bodilyMark b \<longrightarrow> forbidden a \<longrightarrow> forbidden b"
  shows "forbidden covenant"
  using assms by blast

lemma abrahams_prior_faith_and_the_subsequent_sign_of_the_covenant_distinguish_a_profession_of_faith_from_idolatrous_worship:
  fixes covenant carmel :: "'r"
    and bodilyMark professesFaith servesIdol forbiddenUse :: "'r \<Rightarrow> bool"
  assumes "bodilyMark covenant \<and> bodilyMark carmel"
    "professesFaith covenant"
    "\<not> servesIdol covenant"
    "servesIdol carmel"
    "\<forall> r. forbiddenUse r \<longleftrightarrow> servesIdol r"
  shows "(bodilyMark covenant \<and> professesFaith covenant \<and> \<not> forbiddenUse covenant) \<and> forbiddenUse carmel \<and> \<not> (\<forall> r. bodilyMark r \<longrightarrow> forbiddenUse r)"
  using assms by blast

lemma the_psalms_requirement_of_gravity_excludes_the_hasty_meal_only_given_the_identification_of_all_haste_with_levity:
  fixes meal :: "'r"
    and hasty grave suitable :: "'r \<Rightarrow> bool"
  assumes "hasty meal"
    "\<forall> r. hasty r \<longrightarrow> \<not> grave r"
    "\<forall> r. suitable r \<longrightarrow> grave r"
  shows "\<not> suitable meal"
  using assms by blast

lemma the_unleavened_bread_and_readiness_to_travel_can_recall_the_same_hasty_departure_while_the_bitter_food_recalls_the_affliction:
  fixes unleavened readiness bitter :: "'r"
    and haste affliction :: "'e"
    and recalls :: "'r \<Rightarrow> 'e"
  assumes "recalls unleavened = haste"
    "recalls readiness = haste"
    "recalls bitter = affliction"
    "haste \<noteq> affliction"
  shows "recalls unleavened = recalls readiness \<and> recalls readiness \<noteq> recalls bitter \<and> readiness \<noteq> bitter"
  using assms by metis

lemma one_correspondence_for_the_paschal_lamb_does_not_yield_counterparts_for_all_the_sacraments_without_an_exhaustiveness_premise:
  fixes eucharist confirmation anointing :: "'r"
    and newer hasEarlierFigure :: "'r \<Rightarrow> bool"
  assumes "hasEarlierFigure eucharist"
    "newer eucharist \<and> newer confirmation \<and> newer anointing"
    "\<forall> x y. newer x \<longrightarrow> hasEarlierFigure x \<longrightarrow> newer y \<longrightarrow> hasEarlierFigure y"
  shows "hasEarlierFigure confirmation \<and> hasEarlierFigure anointing"
  using assms by blast

lemma the_unopened_way_to_glory_and_the_absence_of_fullness_limit_the_correspondence_while_marriage_already_has_its_natural_office:
  fixes confirmation anointing marriage baptism :: "'r"
    and counterpart natureOffice requiresFullness requiresOpenGlory requiresUnion :: "'r \<Rightarrow> bool"
  assumes "counterpart baptism \<and> natureOffice marriage"
    "requiresFullness confirmation"
    "requiresOpenGlory anointing"
    "requiresUnion marriage"
    "\<forall> r. requiresFullness r \<or> requiresOpenGlory r \<or> requiresUnion r \<longrightarrow> \<not> counterpart r"
  shows "(counterpart baptism \<and> \<not> counterpart confirmation \<and> \<not> counterpart anointing) \<and> (natureOffice marriage \<and> \<not> counterpart marriage) \<and> \<not> (\<forall> r. natureOffice r \<longrightarrow> counterpart r)"
  using assms by blast

lemma the_goodness_of_every_creature_excludes_ritual_impurity_only_if_such_impurity_would_make_the_creature_bad_as_created:
  fixes body :: "'b"
    and createdGood rituallyUnclean :: "'b \<Rightarrow> bool"
  assumes "createdGood body"
    "\<forall> b. rituallyUnclean b \<longrightarrow> \<not> createdGood b"
  shows "\<not> rituallyUnclean body"
  using assms by blast

lemma contact_can_temporarily_exclude_external_participation_without_introducing_a_guilty_will_or_removing_devotion:
  fixes worshipper :: "'p"
    and restricted guilty inwardDevotion externalAccess :: "'p \<Rightarrow> bool"
  assumes "restricted worshipper"
    "\<not> guilty worshipper \<and> inwardDevotion worshipper"
    "\<forall> p. restricted p \<longrightarrow> \<not> externalAccess p"
  shows "(inwardDevotion worshipper \<and> \<not> externalAccess worshipper) \<and> \<not> (\<forall> p. restricted p \<longrightarrow> guilty p)"
  using assms by blast

lemma the_ashes_would_be_unable_to_cleanse_if_a_handler_contracting_impurity_excluded_their_purificatory_use_for_any_recipient:
  fixes ashes :: "'m"
    and handlerUnclean cleansesRecipient :: "'m \<Rightarrow> bool"
  assumes "handlerUnclean ashes"
    "\<forall> m. handlerUnclean m \<longrightarrow> \<not> cleansesRecipient m"
  shows "\<not> cleansesRecipient ashes"
  using assms by blast

lemma the_one_rite_can_mark_the_handler_until_evening_and_remove_the_recipients_contact_impurity_under_different_rules:
  fixes handler recipient :: "'p"
    and handles receivesForContact restrictedAfter eligibleAfter :: "'p \<Rightarrow> bool"
  assumes "handles handler \<and> receivesForContact recipient"
    "\<forall> p. handles p \<longrightarrow> restrictedAfter p"
    "\<forall> p. receivesForContact p \<longrightarrow> eligibleAfter p"
    "\<forall> p. restrictedAfter p \<longrightarrow> \<not> eligibleAfter p"
  shows "(restrictedAfter handler \<and> eligibleAfter recipient) \<and> handler \<noteq> recipient \<and> \<not> (\<forall> p. eligibleAfter p \<longrightarrow> restrictedAfter p)"
  using assms by metis

lemma a_nonbodily_fault_cannot_be_carried_to_another_place_in_the_manner_of_a_material_burden:
  fixes fault :: "'t"
    and bodily transportedMaterially :: "'t \<Rightarrow> bool"
  assumes "\<not> bodily fault"
    "\<forall> t. transportedMaterially t \<longrightarrow> bodily t"
  shows "\<not> transportedMaterially fault"
  using assms by blast

lemma the_emission_of_the_goat_can_signify_remission_even_though_no_fault_is_carried_as_a_body_and_no_sacrifice_is_offered_to_a_demon:
  fixes dismissal :: "'r"
    and fault :: "'f"
    and marksRemission demonOffering :: "'r \<Rightarrow> bool"
    and transported :: "'f \<Rightarrow> bool"
    and signs :: "'r \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "marksRemission dismissal"
    "\<forall> r. marksRemission r \<longrightarrow> signs r fault"
    "\<not> demonOffering dismissal"
    "\<not> transported fault"
  shows "(signs dismissal fault \<and> \<not> demonOffering dismissal) \<and> \<not> (\<forall> r f. signs r f \<longrightarrow> transported f)"
  using assms by blast

lemma the_second_cleansing_is_redundant_if_what_the_priest_does_has_the_same_effect_as_the_prior_healing:
  fixes inspection :: "'o"
    and bodilyHealed needsSameCure :: "'o \<Rightarrow> bool"
  assumes "bodilyHealed inspection"
    "\<forall> t. bodilyHealed t \<longrightarrow> \<not> needsSameCure t"
  shows "\<not> needsSameCure inspection"
  using assms by blast

lemma prior_cleansing_and_later_readmission_explain_the_two_stages_of_the_levitical_examination_without_making_the_priest_the_ordinary_cause_of_healing:
  fixes beforeVisit eighthDay :: "'o"
    and cleansed seeking inspected declaresClean restoredToWorship :: "'o \<Rightarrow> bool"
  assumes "cleansed beforeVisit"
    "seeking beforeVisit"
    "\<not> inspected beforeVisit"
    "\<forall> t. declaresClean t \<longrightarrow> inspected t"
    "declaresClean eighthDay"
    "\<forall> t. declaresClean t \<longrightarrow> restoredToWorship t"
  shows "(\<exists> t. seeking t \<and> cleansed t) \<and> \<not> (\<forall> t. cleansed t \<longrightarrow> declaresClean t) \<and> (restoredToWorship eighthDay \<and> beforeVisit \<noteq> eighthDay)"
proof -
  note time = cleansing_before_priestly_inspection_distinguishes_the_judgment_that_declares_it[where journey=beforeVisit and cleansed=cleansed and seeking=seeking and inspected=inspected and declaresClean=declaresClean, OF assms(1-4)]
  from time assms(3-6) show ?thesis by metis
qed

lemma corporeal_washing_fails_as_an_efficient_cause_of_inward_purity_under_the_objections_distinction_of_the_two_orders:
  fixes washing :: "'r"
    and bodily directlyRemovesGuilt :: "'r \<Rightarrow> bool"
  assumes "bodily washing"
    "\<forall> r. bodily r \<longrightarrow> \<not> directlyRemovesGuilt r"
  shows "\<not> directlyRemovesGuilt washing"
  using assms by blast

lemma the_rule_against_a_lesser_principal_sanctifying_a_greater_subject_excludes_the_oil_only_on_the_principal_cause_reading:
  fixes oil :: "'r"
    and lowerMatter principalSource :: "'r \<Rightarrow> bool"
  assumes "lowerMatter oil"
    "\<forall> r. lowerMatter r \<longrightarrow> \<not> principalSource r"
  shows "\<not> principalSource oil"
  using assms by blast

lemma the_joint_reply_assigns_washing_and_anointing_to_the_designation_of_the_minister_and_to_the_virtues_his_service_requires:
  fixes high lesser :: "'p"
    and headAnointed handsConsecrated signifiesCommunicatedOffice designatedForService :: "'p \<Rightarrow> bool"
  assumes "headAnointed high"
    "handsConsecrated lesser \<and> \<not> headAnointed lesser"
    "\<forall> p. headAnointed p \<longrightarrow> signifiesCommunicatedOffice p"
    "\<forall> p. handsConsecrated p \<longrightarrow> designatedForService p"
  shows "(signifiesCommunicatedOffice high \<and> designatedForService lesser) \<and> high \<noteq> lesser \<and> \<not> (\<forall> p. designatedForService p \<longrightarrow> headAnointed p)"
  using assms by metis

lemma divine_knowledge_of_the_heart_does_not_by_itself_derive_the_exclusion_of_every_visible_criterion_for_priestly_office:
  fixes attire :: "'c"
    and external innerFollowing proper :: "'c \<Rightarrow> bool"
  assumes "external attire"
    "\<forall> c. external c \<longrightarrow> \<not> innerFollowing c"
    "\<forall> c. proper c \<longrightarrow> innerFollowing c"
  shows "\<not> proper attire"
  using assms by blast

lemma the_ornaments_shared_by_the_two_priestly_ranks_and_the_further_marks_of_the_high_priest_distinguish_a_common_virtue_from_a_duty_of_his_office:
  fixes high lesser :: "'p"
    and commonVestment shoulderNames breastpiece mustBearPeople caresForPeople :: "'p \<Rightarrow> bool"
  assumes "commonVestment high \<and> commonVestment lesser"
    "shoulderNames high \<and> breastpiece high \<and> \<not> breastpiece lesser"
    "\<forall> p. shoulderNames p \<longrightarrow> mustBearPeople p"
    "\<forall> p. breastpiece p \<longrightarrow> caresForPeople p"
  shows "(mustBearPeople high \<and> caresForPeople high) \<and> (commonVestment lesser \<and> \<not> breastpiece lesser) \<and> \<not> (\<forall> p. commonVestment p \<longrightarrow> breastpiece p)"
  using assms by blast

lemma the_sanctifying_lord_in_leviticus_and_the_psalms_attribution_of_wisdom_to_divine_works_support_a_rationale_for_the_rites:
  fixes rite :: "'r"
    and divinelyInstituted wiselyOrdered hasReason :: "'r \<Rightarrow> bool"
  assumes "divinelyInstituted rite"
    "\<forall> r. divinelyInstituted r \<longrightarrow> wiselyOrdered r"
    "\<forall> r. wiselyOrdered r \<longrightarrow> hasReason r"
  shows "hasReason rite"
  using assms by blast

datatype class_of_worshippers = WorshipPeople | WorshipMinisters
datatype rite_function = RiteInitiation | RiteParticipation | RiteRemoval
datatype listed_rite = RiteCircumcision | RiteConsecration | RitePassover | PriestlyOfferings | GeneralPurifications | MinisterialWashing
fun assigned_rite :: "class_of_worshippers \<Rightarrow> rite_function \<Rightarrow> listed_rite" where
  "assigned_rite WorshipPeople RiteInitiation = RiteCircumcision"
| "assigned_rite WorshipMinisters RiteInitiation = RiteConsecration"
| "assigned_rite WorshipPeople RiteParticipation = RitePassover"
| "assigned_rite WorshipMinisters RiteParticipation = PriestlyOfferings"
| "assigned_rite WorshipPeople RiteRemoval = GeneralPurifications"
| "assigned_rite WorshipMinisters RiteRemoval = MinisterialWashing"

lemma the_three_functions_of_the_rites_are_each_present_for_the_people_and_for_the_ministers_under_different_institutions:
  "[assigned_rite WorshipPeople RiteInitiation, assigned_rite WorshipPeople RiteParticipation, assigned_rite WorshipPeople RiteRemoval] =
    [RiteCircumcision, RitePassover, GeneralPurifications] \<and>
   [assigned_rite WorshipMinisters RiteInitiation, assigned_rite WorshipMinisters RiteParticipation, assigned_rite WorshipMinisters RiteRemoval] =
    [RiteConsecration, PriestlyOfferings, MinisterialWashing] \<and>
   (\<forall>f. assigned_rite WorshipPeople f \<noteq> assigned_rite WorshipMinisters f)"
proof -
  have each: "\<And>f. assigned_rite WorshipPeople f \<noteq> assigned_rite WorshipMinisters f" by (case_tac f; simp)
  then show ?thesis by simp
qed
end
