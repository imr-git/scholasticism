theory Beneficence_And_Its_Circumstances_Disputed
  imports Suffering_Compassion_And_Mercy_Disputed Charity_And_Beneficence
begin

lemma jobs_question_about_giving_to_god_challenges_an_unrestricted_direction_from_love_to_doing_a_benefit:
  fixes loves canBenefit :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and human god :: "'p"
  assumes "loves human god"
    "\<not> canBenefit human god"
  shows "\<not> (\<forall> a b. loves a b \<longrightarrow> canBenefit a b)"
  using assms by blast

lemma attributing_a_gift_to_liberality_excludes_charity_only_if_the_virtue_attribution_is_unique:
  fixes actOf :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and gift :: "'a"
    and liberality charity :: "'h"
  assumes "actOf gift liberality"
    "liberality \<noteq> charity"
    "\<forall> a h k. actOf a h \<longrightarrow> actOf a k \<longrightarrow> h = k"
  shows "\<not> actOf gift charity"
  using assms by blast

lemma the_division_into_due_and_free_gifts_classifies_the_gift_without_itself_excluding_a_general_account_of_beneficence:
  fixes given due just merciful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. given a \<longrightarrow> due a \<or> \<not> due a"
    "\<forall> a. given a \<longrightarrow> due a \<longrightarrow> just a"
    "\<forall> a. given a \<longrightarrow> \<not> due a \<longrightarrow> merciful a"
  shows "\<forall> a. given a \<longrightarrow> just a \<or> merciful a"
  using assms by blast

lemma aristotles_act_of_doing_good_to_a_friend_applies_to_charity_as_friendship:
  fixes friendship :: "'h \<Rightarrow> bool"
    and actOf :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and charity :: "'h"
    and benefitingFriend :: "'a"
  assumes "friendship charity"
    "\<forall> h. friendship h \<longrightarrow> actOf benefitingFriend h"
  shows "actOf benefitingFriend charity"
  using assms by blast

lemma love_in_a_relation_of_dependence_can_generate_honor_in_one_direction_and_provision_in_the_other:
  fixes dependsOn honors providesFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and human god :: "'p"
  assumes "dependsOn human god"
    "\<forall> x y. dependsOn x y \<longrightarrow> honors x y"
    "\<forall> x y. dependsOn x y \<longrightarrow> providesFor y x"
  shows "honors human god \<and> providesFor god human"
  using assms by blast

lemma a_gift_made_to_help_a_friend_can_be_given_while_the_giver_still_wishes_to_keep_it:
  fixes aidsFriend reluctantToPart fullyLiberal :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "aidsFriend gift"
    "reluctantToPart gift"
    "\<forall> a. fullyLiberal a \<longrightarrow> \<not> reluctantToPart a"
  shows "\<exists> a. aidsFriend a \<and> \<not> fullyLiberal a"
  using assms by blast

lemma debt_and_relief_of_misery_supply_further_reasons_applicable_to_the_good_of_the_same_recipient:
  fixes benefits due relievesNeed charitable just merciful :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "benefits act \<and> due act \<and> relievesNeed act"
    "\<forall> a. benefits a \<longrightarrow> charitable a"
    "\<forall> a. due a \<longrightarrow> just a"
    "\<forall> a. relievesNeed a \<longrightarrow> merciful a"
  shows "charitable act \<and> just act \<and> merciful act"
  using assms by blast

lemma augustines_limit_on_reaching_every_recipient_challenges_an_unconditional_duty_to_help_all_at_once:
  fixes reachable mustAssistNow :: "'p \<Rightarrow> bool"
    and distant :: "'p"
  assumes "\<not> reachable distant"
    "\<forall> p. mustAssistNow p \<longrightarrow> reachable p"
  shows "\<not> (\<forall> p. mustAssistNow p)"
  using assms by blast

lemma the_restrictive_reading_of_sirach_excludes_a_universal_duty_under_the_same_description:
  fixes sinner mayAssist :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "sinner person"
    "\<forall> p. sinner p \<longrightarrow> \<not> mayAssist p"
  shows "\<not> (\<forall> p. mayAssist p)"
  using assms by blast

lemma an_illicit_form_of_assistance_challenges_a_rule_permitting_every_benefit_to_every_person:
  fixes aidsSomeone wrongful actOfCharity :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "aidsSomeone act"
    "wrongful act"
    "\<forall> a. actOfCharity a \<longrightarrow> \<not> wrongful a"
  shows "\<not> (\<forall> a. aidsSomeone a \<longrightarrow> actOfCharity a)"
  using assms by blast

lemma galatians_links_a_universal_range_of_recipients_with_a_condition_on_opportunity:
  fixes opportunity shouldHelp :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and recipient :: "'p"
    and occasion :: "'s"
  assumes "opportunity recipient occasion"
    "\<forall> p s. opportunity p s \<longrightarrow> shouldHelp p s"
  shows "shouldHelp recipient occasion"
  using assms by blast

lemma universal_readiness_and_the_absence_of_a_particular_help_at_present_are_consistent:
  fixes goodwill opportunity assisted :: "'p \<Rightarrow> bool"
    and distant :: "'p"
  assumes "\<forall> p. goodwill p"
    "\<not> opportunity distant"
    "\<forall> p. assisted p \<longrightarrow> opportunity p"
  shows "goodwill distant \<and> \<not> assisted distant"
  using assms by (rule general_beneficence_is_exercised_under_concrete_opportunities)

lemma preserving_a_persons_nature_and_fostering_a_fault_present_different_objects_for_assistance:
  fixes supportsNature fostersFault fittingHelp :: "'a \<Rightarrow> bool"
    and food inducement :: "'a"
  assumes "supportsNature food"
    "fostersFault inducement"
    "\<forall> a. supportsNature a \<longrightarrow> fittingHelp a"
    "\<forall> a. fostersFault a \<longrightarrow> \<not> fittingHelp a"
  shows "fittingHelp food \<and> \<not> fittingHelp inducement"
  using assms by blast

lemma a_disciplinary_restriction_on_some_benefits_does_not_determine_emergency_subsistence_aid_by_itself:
  fixes restricted urgentSubsistence justlyPermitted shouldOffer :: "'a \<Rightarrow> bool"
    and withheld food :: "'a"
  assumes "restricted withheld"
    "urgentSubsistence food"
    "justlyPermitted food"
    "\<forall> a. urgentSubsistence a \<longrightarrow> justlyPermitted a \<longrightarrow> shouldOffer a"
  shows "restricted withheld \<and> shouldOffer food"
  using assms by blast

lemma the_invitation_to_the_poor_in_luke_supplies_a_case_against_unconditional_precedence_for_kin:
  fixes closer invitedBefore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and relative guest :: "'p"
  assumes "closer relative guest"
    "invitedBefore guest relative"
    "\<forall> x y. invitedBefore x y \<longrightarrow> \<not> invitedBefore y x"
  shows "\<not> (\<forall> x y. closer x y \<longrightarrow> invitedBefore x y)"
  using assms by (rule extreme_need_can_override_the_usual_priority_of_kinship)

lemma a_competing_public_office_challenges_a_uniform_order_of_assistance_by_family_relation:
  fixes priority :: "'o \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and relative fellowCitizen :: "'p"
    and kinship publicOffice :: "'o"
  assumes "priority kinship relative fellowCitizen"
    "priority publicOffice fellowCitizen relative"
    "\<forall> k x y. priority k x y \<longrightarrow> \<not> priority k y x"
  shows "kinship \<noteq> publicOffice"
  using assms by (rule the_office_of_a_relationship_can_change_which_claim_is_prior)

lemma classifying_repayment_of_any_benefit_as_a_strict_debt_would_assign_it_priority_over_a_free_gift:
  fixes strictDebt freeGift :: "'a \<Rightarrow> bool"
    and prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and repayment familyGift :: "'a"
  assumes "strictDebt repayment"
    "freeGift familyGift"
    "\<forall> a b. strictDebt a \<longrightarrow> freeGift b \<longrightarrow> prior a b"
  shows "prior repayment familyGift"
  using assms by blast

lemma the_direction_of_parental_provision_can_differ_from_the_direction_of_filial_honor:
  fixes owesHonor owesProvision :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and isParent :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and adult child :: "'p"
  assumes "isParent adult child"
    "\<forall> p c. isParent p c \<longrightarrow> owesHonor c p"
    "\<forall> p c. isParent p c \<longrightarrow> owesProvision p c"
  shows "owesHonor child adult \<and> owesProvision adult child"
  using assms by (rule honor_due_to_an_origin_and_provision_due_to_its_recipient_run_in_opposite_directions)

lemma augustines_rule_of_proximity_chooses_between_available_recipients_when_not_everyone_can_be_helped:
  fixes opportunityPriority aidPriority :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one other :: "'p"
  assumes "opportunityPriority one other"
    "\<forall> x y. opportunityPriority x y \<longrightarrow> aidPriority x y"
  shows "aidPriority one other"
  using assms by blast

lemma a_stranger_in_greater_need_can_reverse_the_ordinary_comparison_of_invitations:
  fixes closer helpedFirst :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and relative stranger :: "'p"
  assumes "closer relative stranger"
    "helpedFirst stranger relative"
    "\<forall> x y. helpedFirst x y \<longrightarrow> \<not> helpedFirst y x"
  shows "\<not> (\<forall> x y. closer x y \<longrightarrow> helpedFirst x y)"
  using assms by (rule extreme_need_can_override_the_usual_priority_of_kinship)

lemma a_service_to_a_fellow_member_can_be_directed_to_the_common_good_of_the_community:
  fixes assistsMember servesCommonGood merelyPrivate :: "'a \<Rightarrow> bool"
    and service :: "'a"
  assumes "assistsMember service"
    "servesCommonGood service"
    "\<forall> a. servesCommonGood a \<longrightarrow> \<not> merelyPrivate a"
  shows "\<exists> a. assistsMember a \<and> \<not> merelyPrivate a"
  using assms by blast

lemma returning_what_belongs_to_another_and_repaying_gratitude_have_different_titles:
  fixes belongsToCreditor debtOfGratitude availableForGift :: "'a \<Rightarrow> bool"
    and deposit favor :: "'a"
  assumes "belongsToCreditor deposit"
    "debtOfGratitude favor"
    "\<forall> a. belongsToCreditor a \<longrightarrow> \<not> availableForGift a"
  shows "\<not> availableForGift deposit \<and> debtOfGratitude favor"
  using assms by blast

lemma a_parents_urgent_need_can_make_provision_due_from_the_child_despite_the_ordinary_direction_of_provision:
  fixes receivedFrom mustProvide :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and inNeed :: "'p \<Rightarrow> bool"
    and child parent :: "'p"
  assumes "receivedFrom child parent"
    "inNeed parent"
    "\<forall> c p. receivedFrom c p \<longrightarrow> inNeed p \<longrightarrow> mustProvide c p"
  shows "mustProvide child parent"
  using assms by (rule urgent_need_and_a_received_benefit_can_make_provision_by_a_child_due_to_a_parent)

lemma separate_commands_for_love_and_beneficence_would_require_separate_habits_only_through_an_injectivity_assumption:
  fixes habitOf :: "'a \<Rightarrow> 'h"
    and loving helping :: "'a"
  assumes "loving \<noteq> helping"
    "\<forall> a b. habitOf a = habitOf b \<longrightarrow> a = b"
  shows "habitOf loving \<noteq> habitOf helping"
  using assms by blast

lemma an_individual_vice_opposing_an_act_implies_a_special_virtue_only_under_a_pairing_assumption:
  fixes specialVice separateVirtue :: "'a \<Rightarrow> bool"
    and opposed :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and harm benefit :: "'a"
  assumes "specialVice harm"
    "opposed harm benefit"
    "\<forall> a b. specialVice a \<longrightarrow> opposed a b \<longrightarrow> separateVirtue b"
  shows "separateVirtue benefit"
  using assms by blast

lemma many_kinds_of_benefits_would_give_many_kinds_of_habit_only_if_classification_of_acts_controlled_classification_of_habits:
  fixes benefitKind :: "'a \<Rightarrow> 'k"
    and habit :: "'a \<Rightarrow> 'h"
    and giving teaching :: "'a"
  assumes "benefitKind giving \<noteq> benefitKind teaching"
    "\<forall> a b. habit a = habit b \<longrightarrow> benefitKind a = benefitKind b"
  shows "habit giving \<noteq> habit teaching"
  using assms by blast

lemma external_execution_of_interior_goodwill_can_share_its_habit_through_the_formal_good:
  fixes formalGood :: "'a \<Rightarrow> 'g"
    and habitKind :: "'a \<Rightarrow> 'k"
    and willing doing :: "'a"
  assumes "formalGood willing = formalGood doing"
    "\<forall> a b. formalGood a = formalGood b \<longrightarrow> habitKind a = habitKind b"
  shows "habitKind willing = habitKind doing"
  using assms by (rule the_general_good_of_a_friend_is_one_formal_object_for_love_and_beneficence)

lemma the_same_habit_can_direct_two_distinct_acts_each_governed_by_its_own_precept:
  fixes commanded :: "'a \<Rightarrow> bool"
    and habit :: "'a \<Rightarrow> 'h"
    and love gift :: "'a"
  assumes "commanded love \<and> commanded gift"
    "love \<noteq> gift"
    "habit love = habit gift"
  shows "\<not> (\<forall> a b. commanded a \<longrightarrow> commanded b \<longrightarrow> habit a = habit b \<longrightarrow> a = b)"
  using assms by blast

lemma the_general_description_of_harm_and_its_more_specific_descriptions_can_both_apply_to_one_act:
  fixes harmsNeighbor opposedToLove actOfSpecialVice :: "'a \<Rightarrow> bool"
    and theft :: "'a"
  assumes "harmsNeighbor theft"
    "actOfSpecialVice theft"
    "\<forall> a. harmsNeighbor a \<longrightarrow> opposedToLove a"
  shows "opposedToLove theft \<and> actOfSpecialVice theft"
  using assms by blast

lemma different_material_benefits_may_fall_under_one_formal_reason_for_goodwill:
  fixes kind :: "'a \<Rightarrow> 'k"
    and formalGood :: "'a \<Rightarrow> 'g"
    and habitKind :: "'a \<Rightarrow> 'h"
    and one other :: "'a"
  assumes "kind one \<noteq> kind other"
    "formalGood one = formalGood other"
    "\<forall> a b. formalGood a = formalGood b \<longrightarrow> habitKind a = habitKind b"
  shows "kind one \<noteq> kind other \<and> habitKind one = habitKind other"
proof
  show "kind one \<noteq> kind other" using assms(1) .
  show "habitKind one = habitKind other"
    using assms(2,3) by (rule the_general_good_of_a_friend_is_one_formal_object_for_love_and_beneficence)
qed

end
