theory Changing_Conditions_Custom_And_Entrusted_Dispensation
  imports Moral_Change_Of_Law Conscience_Justice_The_Ruler_And_The_Limits_Of_Literal_Application
begin

lemma the_immutability_of_a_source_transfers_to_the_derived_rule_only_on_an_inheritance_premise:
  fixes natural civil :: "'r"
    and stable :: "'r \<Rightarrow> bool"
    and derived :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "stable natural"
    "derived civil natural"
    "\<forall> r s. derived r s \<longrightarrow> stable s \<longrightarrow> stable r"
  shows "stable civil"
  using assms by blast

lemma a_permanent_principle_can_delimit_two_different_civil_determinations_under_changed_conditions:
  fixes early late :: "'t"
    and ruleAt :: "'t \<Rightarrow> 'r"
    and suits :: "'t \<Rightarrow> 'r \<Rightarrow> bool"
    and primary :: "bool"
  assumes "primary"
    "suits early (ruleAt early) \<and> suits late (ruleAt late)"
    "ruleAt early \<noteq> ruleAt late"
  shows "primary \<and> (\<exists> r. suits early r) \<and> (\<exists> r. suits late r) \<and> early \<noteq> late"
proof -
  note different = different_civil_determinations_can_fit_different_conditions_under_one_common_requirement[where first=early and second=late and optionFor=ruleAt and fits=suits, OF assms(2,3)]
  from different assms(1) show ?thesis by blast
qed

lemma absolute_invariance_of_every_measure_would_exclude_revision_of_any_rule_that_measures_actions:
  fixes law :: "'r"
    and earlier later :: "'t"
    and measures :: "'r \<Rightarrow> bool"
    and content :: "'r \<Rightarrow> 't \<Rightarrow> 't"
  assumes "measures law"
    "\<forall> r. measures r \<longrightarrow> (\<forall> s t. content r s = content r t)"
  shows "content law earlier = content law later"
  using assms by blast

lemma a_measure_subject_to_incompatible_requirements_in_successive_conditions_cannot_remain_fitting_by_retaining_identical_content:
  fixes early late :: "'r"
    and firstFit laterFit :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. firstFit r \<longrightarrow> r = early"
    "\<forall> r. laterFit r \<longrightarrow> r = late"
    "early \<noteq> late"
  shows "\<not> (\<exists> r. firstFit r \<and> laterFit r)"
  using assms by metis

lemma regarding_legal_rectitude_as_absolute_would_perpetuate_a_law_which_was_once_right:
  fixes first subsequent :: "'t"
    and right law :: "'t \<Rightarrow> bool"
  assumes "law first"
    "\<forall> t. law t \<longrightarrow> right t"
    "right first \<longrightarrow> right subsequent"
    "right subsequent \<longrightarrow> law subsequent"
  shows "law subsequent"
  using assms by blast

lemma a_once_right_rule_can_cease_to_be_right_when_its_proportion_to_public_utility_ceases:
  fixes first later :: "'t"
    and right proportionate :: "'t \<Rightarrow> bool"
  assumes "right first"
    "\<not> proportionate later"
    "\<forall> t. right t \<longrightarrow> proportionate t"
  shows "(right first \<and> \<not> right later) \<and> \<not> (\<forall> s t. right s \<longrightarrow> right t)"
proof -
  note change = altered_circumstances_can_remove_a_laws_fitness[where earlier=first and later=later and fit=right and suitableConditions=proportionate, OF assms]
  from change show ?thesis by blast
qed

lemma augustines_contrast_between_a_temperate_electorate_and_sale_of_votes_exhibits_a_just_change_in_a_temporal_law:
  fixes earlier later :: "'t"
    and trustworthy sellsVotes entitled :: "'t \<Rightarrow> bool"
  assumes "trustworthy earlier"
    "sellsVotes later"
    "\<forall> t. trustworthy t \<longrightarrow> entitled t"
    "\<forall> t. sellsVotes t \<longrightarrow> \<not> entitled t"
  shows "(entitled earlier \<and> \<not> entitled later) \<and> earlier \<noteq> later"
  using assms by metis

lemma a_technical_improvement_justifies_legislative_revision_only_if_the_ground_for_changing_an_art_carries_over_to_law:
  fixes revision :: "'c"
    and betterDesign changeInArt changeInLaw :: "'c \<Rightarrow> bool"
  assumes "betterDesign revision"
    "\<forall> c. betterDesign c \<longrightarrow> changeInArt c"
    "\<forall> c. changeInArt c \<longrightarrow> changeInLaw c"
  shows "changeInLaw revision"
  using assms by blast

lemma a_reform_with_positive_gain_can_still_fail_a_common_good_test_that_counts_the_cost_of_breaking_custom:
  fixes admissible :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> gain loss. admissible gain loss \<longrightarrow> loss \<le> gain"
  shows "\<exists>gain loss :: nat. 0 < gain \<and> \<not> admissible gain loss"
proof -
  obtain gain loss :: nat where p: "0 < gain" and n: "\<not> loss \<le> gain" using some_gain_can_fail_to_offset_loss by blast
  have "\<not> admissible gain loss" using n assms by blast
  with p show ?thesis by blast
qed

lemma successful_removal_of_an_old_defect_establishes_some_reason_to_revise_without_deciding_every_proposed_improvement:
  fixes reform :: "'r"
    and improves removesDefect warranted :: "'r \<Rightarrow> bool"
  assumes "improves reform \<and> removesDefect reform"
    "\<forall> r. removesDefect r \<longrightarrow> warranted r"
  shows "\<exists> r. improves r \<and> warranted r"
  using assms by blast

lemma the_existence_of_a_necessary_reform_is_compatible_with_leaving_a_smaller_improvement_unenacted:
  fixes major minor :: "'r"
    and improves necessary offsetsCost enact :: "'r \<Rightarrow> bool"
  assumes "improves major \<and> necessary major"
    "improves minor \<and> \<not> offsetsCost minor"
    "\<forall> r. necessary r \<longrightarrow> enact r"
    "\<forall> r. enact r \<longrightarrow> offsetsCost r"
  shows "(\<exists> r. improves r \<and> enact r) \<and> \<not> (\<forall> r. improves r \<longrightarrow> enact r)"
  using assms by blast

lemma later_experience_can_reveal_a_relevant_detail_which_an_earlier_framer_did_not_yet_know:
  fixes early late :: "'t"
    and fact :: "'f"
    and knows :: "'t \<Rightarrow> 'f \<Rightarrow> bool"
    and bearsOnRule :: "'f \<Rightarrow> bool"
  assumes "\<not> knows early fact \<and> knows late fact"
    "bearsOnRule fact"
  shows "(\<exists> f. bearsOnRule f \<and> \<not> knows early f \<and> knows late f) \<and> early \<noteq> late"
  using assms by metis

lemma the_canonical_rebuke_of_a_break_with_received_traditions_has_an_inherited_practice_as_its_object:
  fixes tradition :: "'r"
    and inherited broken subjectToRebuke :: "'r \<Rightarrow> bool"
  assumes "inherited tradition"
    "\<forall> r. inherited r \<longrightarrow> broken r \<longrightarrow> subjectToRebuke r"
  shows "(broken tradition \<longrightarrow> subjectToRebuke tradition) \<and> (\<not> subjectToRebuke tradition \<longrightarrow> \<not> broken tradition)"
  using assms by blast

lemma a_customs_inability_to_change_the_divine_source_excludes_change_to_civil_law_only_if_the_two_scopes_must_coincide:
  fixes practice :: "'c"
    and changesDivine changesCivil :: "'c \<Rightarrow> bool"
  assumes "\<not> changesDivine practice"
    "\<forall> c. changesCivil c \<longrightarrow> changesDivine c"
  shows "\<not> changesCivil practice"
  using assms by blast

lemma even_well_established_human_usage_lacks_authority_to_supersede_a_divine_precept:
  fixes practice :: "'c"
    and repeated human hasDivineAuthority supersedes :: "'c \<Rightarrow> bool"
  assumes "repeated practice \<and> human practice"
    "\<forall> c. human c \<longrightarrow> \<not> hasDivineAuthority c"
    "\<forall> c. supersedes c \<longrightarrow> hasDivineAuthority c"
  shows "(repeated practice \<and> \<not> supersedes practice) \<and> \<not> (\<forall> c. repeated c \<longrightarrow> supersedes c)"
  using assms by blast

lemma repetition_of_breaches_could_never_generate_a_good_custom_if_every_act_outside_the_wording_were_wrong:
  fixes practice :: "'c"
    and inPractice :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and outside wrong :: "'a \<Rightarrow> bool"
    and good law :: "'c \<Rightarrow> bool"
  assumes "\<forall> a. inPractice a practice \<longrightarrow> outside a"
    "\<forall> a. outside a \<longrightarrow> wrong a"
    "(\<forall> a. inPractice a practice \<longrightarrow> wrong a) \<longrightarrow> \<not> good practice"
    "\<forall> c. law c \<longrightarrow> good c"
  shows "\<not> law practice"
  using assms by blast

lemma an_act_beyond_the_words_can_be_innocent_when_the_reason_for_the_general_rule_fails_in_its_case:
  fixes exceptional ordinary :: "'c"
    and outside reasonFails useful practicable blameworthy lawPrevails :: "'c \<Rightarrow> bool"
  assumes "outside exceptional \<and> reasonFails exceptional"
    "\<forall> c. reasonFails c \<longrightarrow> \<not> blameworthy c"
    "useful ordinary \<and> practicable ordinary"
    "\<forall> c. useful c \<longrightarrow> practicable c \<longrightarrow> lawPrevails c"
  shows "(outside exceptional \<and> \<not> blameworthy exceptional) \<and> lawPrevails ordinary \<and> \<not> (\<forall> c. outside c \<longrightarrow> blameworthy c)"
  using assms by blast

lemma an_argument_from_the_individuals_lack_of_public_office_requires_all_customary_authority_to_come_from_an_individual_legislator:
  fixes contributes legislates :: "'p \<Rightarrow> bool"
    and force :: "bool"
  assumes "\<forall> p. contributes p \<longrightarrow> \<not> legislates p"
    "force \<longrightarrow> (\<exists> p. contributes p \<and> legislates p)"
  shows "\<not> force"
  using assms by blast

lemma public_assent_in_a_free_community_and_toleration_by_the_legislating_superior_supply_different_authorities_for_custom:
  fixes free dependent :: "'c"
    and repeated publicAssent tolerated ownPower authorized expresses force :: "'c \<Rightarrow> bool"
  assumes "repeated free \<and> repeated dependent"
    "publicAssent free \<and> ownPower free"
    "tolerated dependent \<and> \<not> ownPower dependent"
    "\<forall> c. publicAssent c \<longrightarrow> ownPower c \<longrightarrow> authorized c"
    "\<forall> c. tolerated c \<longrightarrow> authorized c"
    "\<forall> c. repeated c \<longrightarrow> expresses c"
    "\<forall> c. authorized c \<longrightarrow> expresses c \<longrightarrow> force c"
  shows "(force free \<and> ownPower free) \<and> (force dependent \<and> \<not> ownPower dependent) \<and> \<not> (\<forall> c. force c \<longrightarrow> ownPower c)"
proof -
  have a: "authorized free" and d: "authorized dependent" using assms(2-5) by blast+
  have f: "force free" and g: "force dependent" using custom_can_show_the_communitys_deliberate_judgment[where repeated=repeated and authorized=authorized and expressesJudgment=expresses and customaryForce=force] assms(1,6,7) a d by blast+
  show ?thesis using f g assms(2,3) by blast
qed

lemma augustines_fasting_example_qualifies_customary_discipline_by_the_absence_of_a_determinate_scriptural_settlement:
  fixes fast :: "'u"
    and openInScripture inherited bindingUsage overrulesScripture :: "'u \<Rightarrow> bool"
  assumes "openInScripture fast"
    "inherited fast"
    "\<forall> u. openInScripture u \<longrightarrow> inherited u \<longrightarrow> bindingUsage u"
    "\<forall> u. openInScripture u \<longrightarrow> \<not> overrulesScripture u"
  shows "(bindingUsage fast \<and> \<not> overrulesScripture fast) \<and> \<not> (\<forall> u. bindingUsage u \<longrightarrow> overrulesScripture u)"
  using assms by blast

lemma preferring_private_convenience_at_the_expense_of_public_good_would_exclude_a_dispensation_if_every_permission_were_such_a_preference:
  fixes permit :: "'c"
    and dispensation sacrificesCommon justified :: "'c \<Rightarrow> bool"
  assumes "dispensation permit"
    "\<forall> c. dispensation c \<longrightarrow> sacrificesCommon c"
    "\<forall> c. sacrificesCommon c \<longrightarrow> \<not> justified c"
  shows "\<not> justified permit"
  using assms by blast

lemma the_public_benefit_of_a_particular_exception_can_explain_how_a_governor_may_favor_a_petitioner_consistently_with_the_laws_end:
  fixes petition :: "'c"
    and entrusted publicGood unusual dispensable privateOnly :: "'c \<Rightarrow> bool"
  assumes "entrusted petition"
    "publicGood petition"
    "unusual petition"
    "\<forall> c. entrusted c \<longrightarrow> publicGood c \<longrightarrow> unusual c \<longrightarrow> dispensable c"
    "\<forall> c. publicGood c \<longrightarrow> \<not> privateOnly c"
  shows "(dispensable petition \<and> \<not> privateOnly petition) \<and> \<not> (\<forall> c. dispensable c \<longrightarrow> privateOnly c)"
proof -
  note permission = dispensation_requires_stewardship_and_a_fit_case[where caseAtHand=petition and entrusted=entrusted and benefitsCommunity=publicGood and exceptional=unusual and justifiedDispensation=dispensable, OF assms(1-4)]
  from permission assms(2,5) show ?thesis by blast
qed

lemma equal_hearing_in_deuteronomy_excludes_case_specific_treatment_only_under_the_objectors_identification_of_difference_with_partiality:
  fixes petition :: "'c"
    and special preferential just :: "'c \<Rightarrow> bool"
  assumes "special petition"
    "\<forall> c. special c \<longrightarrow> preferential c"
    "\<forall> c. preferential c \<longrightarrow> \<not> just c"
  shows "\<not> just petition"
  using assms by blast

lemma different_treatment_on_relevant_grounds_refutes_an_unqualified_identification_of_unequal_treatment_with_partiality:
  fixes caseAtHand :: "'c"
    and different relevant arbitrary preferential :: "'c \<Rightarrow> bool"
  assumes "different caseAtHand \<and> relevant caseAtHand"
    "\<forall> c. relevant c \<longrightarrow> \<not> arbitrary c"
    "\<forall> c. preferential c \<longrightarrow> arbitrary c"
  shows "(different caseAtHand \<and> \<not> preferential caseAtHand) \<and> \<not> (\<forall> c. different c \<longrightarrow> preferential c)"
  using assms by blast

lemma a_human_rules_consonance_with_divine_law_would_transfer_the_limit_on_dispensation_if_every_exception_were_an_exception_to_the_higher_law:
  fixes caseAtHand :: "'c"
    and modifiesDivine modifiesCivil :: "'c \<Rightarrow> bool"
  assumes "\<not> modifiesDivine caseAtHand"
    "\<forall> c. modifiesCivil c \<longrightarrow> modifiesDivine c"
  shows "\<not> modifiesCivil caseAtHand"
  using assms by blast

lemma universally_fitting_principles_secondary_conclusions_with_exceptions_and_reserved_divine_authority_have_different_limits:
  fixes primary secondary official :: "'c"
    and fitsEverywhere failsInCase licensedException delegatedByGod dispensesDivine :: "'c \<Rightarrow> bool"
  assumes "fitsEverywhere primary"
    "\<forall> c. fitsEverywhere c \<longrightarrow> \<not> failsInCase c"
    "failsInCase secondary"
    "\<forall> c. failsInCase c \<longrightarrow> licensedException c"
    "\<forall> c. dispensesDivine c \<longrightarrow> delegatedByGod c"
    "\<not> delegatedByGod official"
  shows "(\<not> failsInCase primary \<and> licensedException secondary) \<and> \<not> dispensesDivine official \<and> primary \<noteq> secondary"
  using assms by metis

lemma pauls_entrusted_gospel_stewardship_exemplifies_an_office_received_and_does_not_require_self_appointment:
  fixes paul :: "'p"
    and gospel :: "'o"
    and entrusted owesAccount :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and appointedSelf :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
  assumes "entrusted paul gospel"
    "\<forall> p x. entrusted p x \<longrightarrow> owesAccount p x"
    "\<not> appointedSelf paul gospel"
  shows "(owesAccount paul gospel \<and> \<not> appointedSelf paul gospel) \<and> \<not> (\<forall> p x. owesAccount p x \<longrightarrow> appointedSelf p x)"
  using assms by blast

end
