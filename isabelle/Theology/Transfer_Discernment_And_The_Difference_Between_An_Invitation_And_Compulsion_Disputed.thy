theory Transfer_Discernment_And_The_Difference_Between_An_Invitation_And_Compulsion_Disputed
  imports Formation_The_Claims_Of_Parents_And_The_Duration_Of_Pastoral_Care_Disputed
begin

lemma the_gloss_on_hebrews_rebukes_leaving_to_appear_just_which_has_an_end_distinct_from_seeking_growth_in_justice:
  fixes transfers seeksAppearance seeksJustice :: "'a \<Rightarrow> bool"
    and presumption devotion :: "'a"
  assumes "transfers presumption \<and> seeksAppearance presumption"
    "transfers devotion \<and> seeksJustice devotion \<and> \<not> seeksAppearance devotion"
  shows "(\<exists> a. transfers a \<and> seeksAppearance a) \<and> (\<exists> a. transfers a \<and> seeksJustice a) \<and> \<not> (\<forall> a. transfers a \<longrightarrow> seeksAppearance a)"
  using assms by blast

lemma seeking_to_become_more_just_and_seeking_to_appear_more_just_supply_different_intentions_for_a_similar_transfer:
  fixes transfers seeksAppearance seeksJustice :: "'a \<Rightarrow> bool"
    and presumption devotion :: "'a"
  assumes "transfers presumption \<and> seeksAppearance presumption"
    "transfers devotion \<and> seeksJustice devotion \<and> \<not> seeksAppearance devotion"
  shows "(\<exists> a. transfers a \<and> seeksAppearance a) \<and> (\<exists> a. transfers a \<and> seeksJustice a) \<and> \<not> (\<forall> a. transfers a \<longrightarrow> seeksAppearance a)"
  by (rule the_gloss_on_hebrews_rebukes_leaving_to_appear_just_which_has_an_end_distinct_from_seeking_growth_in_justice[where transfers=transfers and seeksAppearance=seeksAppearance and seeksJustice=seeksJustice and presumption=presumption and devotion=devotion, OF assms])

lemma a_ranking_by_strictness_does_not_alone_resolve_a_transfer_between_regular_canons_and_monks:
  fixes sameOffice stricter :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and clericalMonks layMonks canons :: "'c"
  assumes "stricter clericalMonks canons \<and> sameOffice clericalMonks canons"
    "stricter layMonks canons \<and> \<not> sameOffice layMonks canons"
  shows "(\<exists> c. stricter c canons \<and> sameOffice c canons) \<and> \<not> (\<forall> c. stricter c canons \<longrightarrow> sameOffice c canons)"
  using assms by blast

lemma the_clerical_or_lay_character_of_the_monastic_house_changes_the_comparison_under_the_cited_decrees:
  fixes sameOffice stricter :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and clericalMonks layMonks canons :: "'c"
  assumes "stricter clericalMonks canons \<and> sameOffice clericalMonks canons"
    "stricter layMonks canons \<and> \<not> sameOffice layMonks canons"
  shows "(\<exists> c. stricter c canons \<and> sameOffice c canons) \<and> \<not> (\<forall> c. stricter c canons \<longrightarrow> sameOffice c canons)"
  by (rule a_ranking_by_strictness_does_not_alone_resolve_a_transfer_between_regular_canons_and_monks[where sameOffice=sameOffice and stricter=stricter and clericalMonks=clericalMonks and layMonks=layMonks and canons=canons, OF assms])

lemma a_prior_simple_vow_to_a_more_exact_rule_need_not_override_a_present_solemn_engagement:
  fixes stricterObject strongerBond :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and simple solemn :: "'v"
  assumes "stricterObject simple solemn"
    "strongerBond solemn simple"
    "\<forall> x y. strongerBond x y \<longrightarrow> \<not> strongerBond y x"
  shows "stricterObject simple solemn \<and> \<not> strongerBond simple solemn"
  using assms by blast

lemma a_more_demanding_object_of_a_vow_can_be_attached_to_the_less_binding_of_two_forms_of_commitment:
  fixes stricterObject strongerBond :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and simple solemn :: "'v"
  assumes "stricterObject simple solemn"
    "strongerBond solemn simple"
    "\<forall> x y. strongerBond x y \<longrightarrow> \<not> strongerBond y x"
  shows "stricterObject simple solemn \<and> \<not> strongerBond simple solemn"
  by (rule a_prior_simple_vow_to_a_more_exact_rule_need_not_override_a_present_solemn_engagement[where stricterObject=stricterObject and strongerBond=strongerBond and simple=simple and solemn=solemn, OF assms])

lemma the_permission_given_in_the_cited_synod_for_a_specific_transfer_qualifies_a_universal_prohibition:
  fixes spirituallyBeneficial permitted :: "'a \<Rightarrow> bool"
    and transfer :: "'a"
  assumes "spirituallyBeneficial transfer"
    "\<forall> a. spirituallyBeneficial a \<longrightarrow> permitted a"
  shows "\<exists> a. spirituallyBeneficial a \<and> permitted a"
  using assms by blast

lemma encouraging_an_applicant_to_consider_entry_can_leave_the_full_period_of_probation_in_place:
  fixes invited mustTry admittedWithoutTrial :: "'p \<Rightarrow> bool"
    and applicant :: "'p"
  assumes "invited applicant"
    "mustTry applicant"
    "\<forall> p. mustTry p \<longrightarrow> \<not> admittedWithoutTrial p"
  shows "invited applicant \<and> \<not> (\<forall> p. invited p \<longrightarrow> admittedWithoutTrial p)"
  using assms by blast

lemma the_probation_prescribed_by_benedict_is_compatible_with_a_person_having_been_invited_to_consider_the_community:
  fixes invited mustTry admittedWithoutTrial :: "'p \<Rightarrow> bool"
    and applicant :: "'p"
  assumes "invited applicant"
    "mustTry applicant"
    "\<forall> p. mustTry p \<longrightarrow> \<not> admittedWithoutTrial p"
  shows "invited applicant \<and> \<not> (\<forall> p. invited p \<longrightarrow> admittedWithoutTrial p)"
  by (rule encouraging_an_applicant_to_consider_entry_can_leave_the_full_period_of_probation_in_place[where invited=invited and mustTry=mustTry and admittedWithoutTrial=admittedWithoutTrial and applicant=applicant, OF assms])

lemma the_rebuke_in_matthew_twenty_three_can_turn_on_a_teachers_bad_example_and_the_harm_to_the_learner:
  fixes invites badExample harms condemnedHere :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "invites first \<and> badExample first \<and> harms first"
    "invites second \<and> \<not> badExample second"
    "\<forall> a. condemnedHere a \<longleftrightarrow> invites a \<and> badExample a \<and> harms a"
  shows "condemnedHere first \<and> \<not> (\<forall> a. invites a \<longrightarrow> condemnedHere a)"
  using assms by blast

lemma jeromes_reading_requires_the_bad_example_that_makes_the_person_invited_worse_off:
  fixes invites badExample harms condemnedHere :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "invites first \<and> badExample first \<and> harms first"
    "invites second \<and> \<not> badExample second"
    "\<forall> a. condemnedHere a \<longleftrightarrow> invites a \<and> badExample a \<and> harms a"
  shows "condemnedHere first \<and> \<not> (\<forall> a. invites a \<longrightarrow> condemnedHere a)"
  by (rule the_rebuke_in_matthew_twenty_three_can_turn_on_a_teachers_bad_example_and_the_harm_to_the_learner[where invites=invites and badExample=badExample and harms=harms and condemnedHere=condemnedHere and first=first and second=second, OF assms])

lemma a_prior_vow_sets_a_condition_on_an_invitation_to_a_different_community:
  fixes specialCause dispensed permitted :: "'a \<Rightarrow> bool"
    and invitation :: "'a"
  assumes "specialCause invitation"
    "\<not> dispensed invitation"
    "\<forall> a. permitted a \<longrightarrow> specialCause a \<and> dispensed a"
  shows "specialCause invitation \<and> \<not> permitted invitation"
  using assms by blast

lemma an_evident_reason_without_the_required_dispensation_does_not_itself_release_an_existing_vow:
  fixes specialCause dispensed permitted :: "'a \<Rightarrow> bool"
    and invitation :: "'a"
  assumes "specialCause invitation"
    "\<not> dispensed invitation"
    "\<forall> a. permitted a \<longrightarrow> specialCause a \<and> dispensed a"
  shows "specialCause invitation \<and> \<not> permitted invitation"
  by (rule a_prior_vow_sets_a_condition_on_an_invitation_to_a_different_community[where specialCause=specialCause and dispensed=dispensed and permitted=permitted and invitation=invitation, OF assms])

lemma the_joined_curtains_in_exodus_support_an_argument_about_mutual_assistance_only_with_a_typological_reading:
  fixes signifies :: "'c \<Rightarrow> 'p"
    and joined :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and shouldAssist :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'c"
  assumes "joined first second"
    "\<forall> a d. joined a d \<longrightarrow> shouldAssist (signifies a) (signifies d)"
  shows "\<exists> x y. shouldAssist x y"
  using assms by blast

lemma the_communitys_need_to_test_an_applicants_purpose_does_not_make_the_goodness_of_the_end_itself_uncertain:
  fixes settled needsTest :: "'d \<Rightarrow> bool"
    and endOfLife sincerity :: "'d"
  assumes "settled endOfLife"
    "needsTest sincerity"
    "\<forall> d. needsTest d \<longrightarrow> \<not> settled d"
  shows "settled endOfLife \<and> \<not> settled sincerity \<and> endOfLife \<noteq> sincerity"
  using assms by auto

lemma the_receiver_can_have_a_genuine_question_about_sincerity_when_the_goodness_of_the_proposed_end_is_settled:
  fixes settled needsTest :: "'d \<Rightarrow> bool"
    and endOfLife sincerity :: "'d"
  assumes "settled endOfLife"
    "needsTest sincerity"
    "\<forall> d. needsTest d \<longrightarrow> \<not> settled d"
  shows "settled endOfLife \<and> \<not> settled sincerity \<and> endOfLife \<noteq> sincerity"
  by (rule the_communitys_need_to_test_an_applicants_purpose_does_not_make_the_goodness_of_the_end_itself_uncertain[where settled=settled and needsTest=needsTest and endOfLife=endOfLife and sincerity=sincerity, OF assms])

lemma the_proverb_about_consulting_a_friend_does_not_require_every_acquaintance_to_judge_a_vocation:
  fixes close suitable :: "'p \<Rightarrow> bool"
    and faithful obstructive :: "'p"
  assumes "close faithful \<and> suitable faithful"
    "close obstructive \<and> \<not> suitable obstructive"
  shows "(\<exists> p. close p \<and> suitable p) \<and> \<not> (\<forall> p. close p \<longrightarrow> suitable p)"
  using assms by blast

lemma consultation_with_fitting_friends_is_compatible_with_excluding_an_adviser_who_intends_to_frustrate_the_good_in_question:
  fixes close suitable :: "'p \<Rightarrow> bool"
    and faithful obstructive :: "'p"
  assumes "close faithful \<and> suitable faithful"
    "close obstructive \<and> \<not> suitable obstructive"
  shows "(\<exists> p. close p \<and> suitable p) \<and> \<not> (\<forall> p. close p \<longrightarrow> suitable p)"
  by (rule the_proverb_about_consulting_a_friend_does_not_require_every_acquaintance_to_judge_a_vocation[where close=close and suitable=suitable and faithful=faithful and obstructive=obstructive, OF assms])

lemma the_cost_of_the_tower_in_luke_requires_a_practical_judgment_that_does_not_reopen_every_question_about_the_end:
  fixes settled toConsider :: "'d \<Rightarrow> bool"
    and goal resources :: "'d"
  assumes "settled goal"
    "toConsider resources"
    "\<forall> d. toConsider d \<longrightarrow> \<not> settled d"
  shows "settled goal \<and> \<not> settled resources"
  by (rule certainty_about_an_end_can_leave_room_for_counsel_about_its_means[where settled=settled and openToCounsel=toConsider and endOfLife=goal and mannerOfEntry=resources, OF assms])

lemma augustines_reading_of_the_tower_distinguishes_wanting_the_means_from_having_actually_supplied_them:
  fixes wantsMeans actuallyRenounces meetsCondition :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "wantsMeans first \<and> actuallyRenounces first"
    "wantsMeans second \<and> \<not> actuallyRenounces second"
    "\<forall> p. meetsCondition p \<longleftrightarrow> actuallyRenounces p"
  shows "meetsCondition first \<and> \<not> (\<forall> p. wantsMeans p \<longrightarrow> meetsCondition p)"
  using assms by blast

lemma the_prompt_response_of_peter_and_andrew_gives_a_case_without_protracted_prior_consultation:
  fixes called respondedPromptly lengthyDelay :: "'p \<Rightarrow> bool"
    and peter andrew :: "'p"
  assumes "called peter \<and> respondedPromptly peter"
    "called andrew \<and> respondedPromptly andrew"
    "\<forall> p. respondedPromptly p \<longrightarrow> \<not> lengthyDelay p"
  shows "(\<not> lengthyDelay peter \<and> \<not> lengthyDelay andrew) \<and> \<not> (\<forall> p. called p \<longrightarrow> lengthyDelay p)"
  using assms by blast

end
