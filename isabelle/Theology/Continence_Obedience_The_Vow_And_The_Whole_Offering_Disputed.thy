theory Continence_Obedience_The_Vow_And_The_Whole_Offering_Disputed
  imports Vows_And_Promise The_Name_Of_Religion_The_Choice_Of_Exercises_And_Voluntary_Poverty_Disputed
begin

lemma an_apostles_existing_marital_bond_imposes_a_condition_absent_from_the_case_of_goods_he_owns:
  fixes affectsAnothersRight permissible :: "'a \<Rightarrow> bool"
    and leaveProperty leaveSpouse :: "'a"
  assumes "permissible leaveProperty"
    "affectsAnothersRight leaveSpouse"
    "\<forall> a. affectsAnothersRight a \<longrightarrow> \<not> permissible a"
  shows "permissible leaveProperty \<and> \<not> permissible leaveSpouse"
  using assms by blast

lemma peters_prior_marriage_gives_reasons_of_justice_for_a_difference_between_leaving_property_and_leaving_a_spouse:
  fixes affectsAnothersRight permissible :: "'a \<Rightarrow> bool"
    and leaveProperty leaveSpouse :: "'a"
  assumes "permissible leaveProperty"
    "affectsAnothersRight leaveSpouse"
    "\<forall> a. affectsAnothersRight a \<longrightarrow> \<not> permissible a"
  shows "permissible leaveProperty \<and> \<not> permissible leaveSpouse"
  by (rule an_apostles_existing_marital_bond_imposes_a_condition_absent_from_the_case_of_goods_he_owns[where affectsAnothersRight=affectsAnothersRight and permissible=permissible and leaveProperty=leaveProperty and leaveSpouse=leaveSpouse, OF assms])

lemma abrahams_conjugal_chastity_in_act_is_compatible_with_his_readiness_for_continence:
  fixes marriedChastity ready abstains :: "'p \<Rightarrow> bool"
    and abraham :: "'p"
  assumes "marriedChastity abraham"
    "ready abraham"
    "\<not> abstains abraham"
  shows "marriedChastity abraham \<and> ready abraham \<and> \<not> (\<forall> p. ready p \<longrightarrow> abstains p)"
  using assms by blast

lemma augustines_distinction_between_abrahams_habit_and_his_exercise_blocks_an_inference_to_present_abstinence:
  fixes marriedChastity ready abstains :: "'p \<Rightarrow> bool"
    and abraham :: "'p"
  assumes "marriedChastity abraham"
    "ready abraham"
    "\<not> abstains abraham"
  shows "marriedChastity abraham \<and> ready abraham \<and> \<not> (\<forall> p. ready p \<longrightarrow> abstains p)"
  by (rule abrahams_conjugal_chastity_in_act_is_compatible_with_his_readiness_for_continence[where marriedChastity=marriedChastity and ready=ready and abstains=abstains and abraham=abraham, OF assms])

lemma participation_in_some_regular_practices_does_not_entail_undertaking_an_entire_professed_rule:
  fixes shares :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and community :: "'c"
    and prayer profession :: "'a"
  assumes "shares community prayer"
    "\<not> shares community profession"
  shows "(\<exists> a. shares community a) \<and> \<not> (\<forall> a. shares community a)"
  using assms by blast

lemma a_qualified_description_of_a_community_can_identify_a_shared_observance_while_leaving_another_unassumed:
  fixes shares :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and community :: "'c"
    and prayer profession :: "'a"
  assumes "shares community prayer"
    "\<not> shares community profession"
  shows "(\<exists> a. shares community a) \<and> \<not> (\<forall> a. shares community a)"
  by (rule participation_in_some_regular_practices_does_not_entail_undertaking_an_entire_professed_rule[where shares=shares and community=community and prayer=prayer and profession=profession, OF assms])

lemma pauls_concern_for_undivided_service_supplies_the_end_of_the_professed_continence_in_view:
  fixes professed released available :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "professed person"
    "\<forall> p. professed p \<longrightarrow> released p"
    "\<forall> p. released p \<longrightarrow> available p"
  shows "available person"
  by (rule continence_can_release_someone_from_the_peculiar_cares_of_married_life[where vowedContinence=professed and freeFromMaritalCares=released and availableForService=available and religious=person, OF assms])

lemma obedience_to_a_precept_common_to_everyone_can_coexist_with_an_additional_undertaking_of_direction:
  fixes common undertaken :: "'a \<Rightarrow> bool"
    and ordinary additional :: "'a"
  assumes "common ordinary"
    "undertaken additional"
    "\<not> common additional"
  shows "(\<exists> a. common a) \<and> \<not> (\<forall> a. undertaken a \<longrightarrow> common a)"
  using assms by blast

lemma the_additional_undertaking_of_regular_exercises_has_a_wider_scope_than_the_common_duties_of_virtue:
  fixes common undertaken :: "'a \<Rightarrow> bool"
    and ordinary additional :: "'a"
  assumes "common ordinary"
    "undertaken additional"
    "\<not> common additional"
  shows "(\<exists> a. common a) \<and> \<not> (\<forall> a. undertaken a \<longrightarrow> common a)"
  by (rule obedience_to_a_precept_common_to_everyone_can_coexist_with_an_additional_undertaking_of_direction[where common=common and undertaken=undertaken and ordinary=ordinary and additional=additional, OF assms])

lemma exercised_discernment_need_not_exclude_continued_obedience_by_the_person_who_has_acquired_it:
  fixes mature needsAcquisition preserves obeys :: "'p \<Rightarrow> bool"
    and practiced :: "'p"
  assumes "mature practiced \<and> \<not> needsAcquisition practiced"
    "preserves practiced"
    "\<forall> p. preserves p \<longrightarrow> obeys p"
  shows "mature practiced \<and> obeys practiced \<and> \<not> (\<forall> p. obeys p \<longrightarrow> needsAcquisition p)"
  using assms by blast

lemma continuing_the_exercise_can_preserve_the_habit_after_the_learner_has_acquired_it:
  fixes mature needsAcquisition preserves obeys :: "'p \<Rightarrow> bool"
    and practiced :: "'p"
  assumes "mature practiced \<and> \<not> needsAcquisition practiced"
    "preserves practiced"
    "\<forall> p. preserves p \<longrightarrow> obeys p"
  shows "mature practiced \<and> obeys practiced \<and> \<not> (\<forall> p. obeys p \<longrightarrow> needsAcquisition p)"
  by (rule exercised_discernment_need_not_exclude_continued_obedience_by_the_person_who_has_acquired_it[where mature=mature and needsAcquisition=needsAcquisition and preserves=preserves and obeys=obeys and practiced=practiced, OF assms])

lemma exemption_from_a_diocesan_superior_does_not_remove_every_superior_recognized_in_the_reply:
  fixes owes :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and hermit diocesan pontiff :: "'p"
  assumes "\<not> owes hermit diocesan"
    "owes hermit pontiff"
  shows "\<not> owes hermit diocesan \<and> (\<exists> s. owes hermit s) \<and> \<not> (\<forall> s. \<not> owes hermit s)"
  using assms by blast

lemma a_hermit_or_exempt_superior_can_still_have_an_obligation_to_an_authority_outside_the_immediate_community:
  fixes owes :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and hermit diocesan pontiff :: "'p"
  assumes "\<not> owes hermit diocesan"
    "owes hermit pontiff"
  shows "\<not> owes hermit diocesan \<and> (\<exists> s. owes hermit s) \<and> \<not> (\<forall> s. \<not> owes hermit s)"
  by (rule exemption_from_a_diocesan_superior_does_not_remove_every_superior_recognized_in_the_reply[where owes=owes and hermit=hermit and diocesan=diocesan and pontiff=pontiff, OF assms])

lemma an_undertaking_governing_the_whole_course_of_a_life_can_exclude_a_particular_indifferent_act:
  fixes pertains bound :: "'a \<Rightarrow> bool"
    and prayer incidental :: "'a"
  assumes "pertains prayer"
    "\<forall> a. bound a \<longleftrightarrow> pertains a"
    "\<not> pertains incidental"
  shows "bound prayer \<and> \<not> (\<forall> a. bound a)"
  using assms by blast

lemma the_rule_governing_acts_relevant_to_the_religious_end_leaves_a_merely_indifferent_movement_outside_its_scope:
  fixes pertains bound :: "'a \<Rightarrow> bool"
    and prayer incidental :: "'a"
  assumes "pertains prayer"
    "\<forall> a. bound a \<longleftrightarrow> pertains a"
    "\<not> pertains incidental"
  shows "bound prayer \<and> \<not> (\<forall> a. bound a)"
  by (rule an_undertaking_governing_the_whole_course_of_a_life_can_exclude_a_particular_indifferent_act[where pertains=pertains and bound=bound and prayer=prayer and incidental=incidental, OF assms])

lemma a_freely_chosen_obligation_can_move_a_person_to_an_act_which_considered_alone_the_person_dislikes:
  fixes chosenBond likesTask voluntary coerced :: "'a \<Rightarrow> bool"
    and service :: "'a"
  assumes "chosenBond service"
    "\<not> likesTask service"
    "\<forall> a. chosenBond a \<longrightarrow> voluntary a"
    "\<forall> a. coerced a \<longrightarrow> \<not> voluntary a"
  shows "voluntary service \<and> \<not> likesTask service \<and> \<not> coerced service"
  using assms by blast

lemma the_freedom_with_which_the_undertaking_was_chosen_distinguishes_obedience_from_coercion:
  fixes chosenBond likesTask voluntary coerced :: "'a \<Rightarrow> bool"
    and service :: "'a"
  assumes "chosenBond service"
    "\<not> likesTask service"
    "\<forall> a. chosenBond a \<longrightarrow> voluntary a"
    "\<forall> a. coerced a \<longrightarrow> \<not> voluntary a"
  shows "voluntary service \<and> \<not> likesTask service \<and> \<not> coerced service"
  by (rule a_freely_chosen_obligation_can_move_a_person_to_an_act_which_considered_alone_the_person_dislikes[where chosenBond=chosenBond and likesTask=likesTask and voluntary=voluntary and coerced=coerced and service=service, OF assms])

lemma the_call_to_follow_christ_and_pauls_account_of_his_obedience_identify_a_feature_for_imitation:
  fixes exemplary praised fitting :: "'a \<Rightarrow> bool"
    and obedience :: "'a"
  assumes "exemplary obedience"
    "praised obedience"
    "\<forall> a. exemplary a \<longrightarrow> praised a \<longrightarrow> fitting a"
  shows "fitting obedience"
  using assms by blast

lemma the_absence_of_the_word_vow_in_matthew_does_not_settle_the_duration_of_the_following_it_commands:
  fixes explicitlyNamed steadies relevant :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "\<not> explicitlyNamed vow"
    "steadies vow"
    "\<forall> a. steadies a \<longrightarrow> relevant a"
  shows "relevant vow \<and> \<not> (\<forall> a. relevant a \<longrightarrow> explicitlyNamed a)"
  using assms by blast

lemma steadfast_following_explains_the_relevance_of_a_means_not_expressly_named_in_matthew_nineteen:
  fixes explicitlyNamed steadies relevant :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "\<not> explicitlyNamed vow"
    "steadies vow"
    "\<forall> a. steadies a \<longrightarrow> relevant a"
  shows "relevant vow \<and> \<not> (\<forall> a. relevant a \<longrightarrow> explicitlyNamed a)"
  by (rule the_absence_of_the_word_vow_in_matthew_does_not_settle_the_duration_of_the_following_it_commands[where explicitlyNamed=explicitlyNamed and steadies=steadies and relevant=relevant and vow=vow, OF assms])

lemma a_present_performance_cannot_exhibit_a_later_part_of_a_life_that_unfolds_successively:
  fixes dueOn :: "nat \<Rightarrow> 'a \<Rightarrow> bool"
    and futureAct :: "'a"
  assumes "dueOn 1 futureAct"
    "\<not> dueOn 0 futureAct"
  shows "(\<exists> t. dueOn t futureAct) \<and> \<not> (\<forall> t. dueOn t futureAct \<longrightarrow> dueOn 0 futureAct)"
  using assms by blast

lemma gregorys_whole_life_offering_can_include_a_future_act_which_cannot_yet_be_given_by_present_performance:
  fixes dueOn :: "nat \<Rightarrow> 'a \<Rightarrow> bool"
    and futureAct :: "'a"
  assumes "dueOn 1 futureAct"
    "\<not> dueOn 0 futureAct"
  shows "(\<exists> t. dueOn t futureAct) \<and> \<not> (\<forall> t. dueOn t futureAct \<longrightarrow> dueOn 0 futureAct)"
  by (rule a_present_performance_cannot_exhibit_a_later_part_of_a_life_that_unfolds_successively[where dueOn=dueOn and futureAct=futureAct, OF assms])

lemma the_unvowed_gift_in_augustines_argument_does_not_exhaust_what_can_be_freely_given:
  "\<exists>d. dedicated_under_vow d \<and> \<not> dedicated_by_performance d"
  by (rule conjunct2[OF a_performed_vow_dedicates_a_choice_as_well_as_an_act])

lemma the_gift_of_future_choice_supplies_the_further_object_of_the_free_dedication_described_to_armentarius_and_paulina:
  "\<not> (\<forall>d. dedicated_under_vow d \<longrightarrow> dedicated_by_performance d)"
  using the_unvowed_gift_in_augustines_argument_does_not_exhaust_what_can_be_freely_given by blast

lemma the_nazirite_vow_supplies_a_scriptural_type_when_gregorys_gloss_connects_its_consecration_to_later_profession:
  fixes underVow signifies analogous :: "'t \<Rightarrow> bool"
    and nazirite :: "'t"
  assumes "underVow nazirite"
    "signifies nazirite"
    "\<forall> t. underVow t \<longrightarrow> signifies t \<longrightarrow> analogous t"
  shows "analogous nazirite"
  using assms by blast

lemma an_interior_act_can_be_the_end_of_the_practice_without_itself_being_an_additional_constitutive_vow:
  fixes isEnd isExercise :: "'a \<Rightarrow> bool"
    and patience :: "'a"
  assumes "isEnd patience"
    "\<not> isExercise patience"
  shows "\<not> (\<forall> a. isEnd a \<longrightarrow> isExercise a)"
  using assms by blast

lemma pauls_patience_and_kindness_specify_acts_of_the_end_to_which_the_professed_exercises_are_ordered:
  fixes isEnd isExercise :: "'a \<Rightarrow> bool"
    and patience :: "'a"
  assumes "isEnd patience"
    "\<not> isExercise patience"
  shows "\<not> (\<forall> a. isEnd a \<longrightarrow> isExercise a)"
  by (rule an_interior_act_can_be_the_end_of_the_practice_without_itself_being_an_additional_constitutive_vow[where isEnd=isEnd and isExercise=isExercise and patience=patience, OF assms])

lemma the_presence_of_many_observances_does_not_require_a_distinct_principal_vow_for_each_observance:
  fixes reference :: "'a \<Rightarrow> 'v"
    and reading visiting :: "'a"
    and obedience :: "'v"
  assumes "reading \<noteq> visiting"
    "reference reading = obedience"
    "reference visiting = obedience"
  shows "\<not> (\<forall> a b. reference a = reference b \<longrightarrow> a = b)"
  using assms by blast

lemma reading_and_visiting_the_sick_can_be_distinct_observances_referred_to_the_same_vow_of_obedience:
  fixes reference :: "'a \<Rightarrow> 'v"
    and reading visiting :: "'a"
    and obedience :: "'v"
  assumes "reading \<noteq> visiting"
    "reference reading = obedience"
    "reference visiting = obedience"
  shows "\<not> (\<forall> a b. reference a = reference b \<longrightarrow> a = b)"
  by (rule the_presence_of_many_observances_does_not_require_a_distinct_principal_vow_for_each_observance[where reference=reference and reading=reading and visiting=visiting and obedience=obedience, OF assms])

lemma direction_of_voluntary_acts_can_leave_a_distinct_matter_for_the_vows_concerning_sensible_appetite:
  fixes directWill otherVow :: "'d \<Rightarrow> bool"
    and attachment :: "'d"
  assumes "\<not> directWill attachment"
    "otherVow attachment"
  shows "(\<exists> d. otherVow d \<and> \<not> directWill d) \<and> \<not> (\<forall> d. otherVow d \<longrightarrow> directWill d)"
  using assms by blast

lemma an_attachment_in_which_sensible_appetite_has_a_part_explains_the_further_direct_matter_of_the_other_vows:
  fixes directWill otherVow :: "'d \<Rightarrow> bool"
    and attachment :: "'d"
  assumes "\<not> directWill attachment"
    "otherVow attachment"
  shows "(\<exists> d. otherVow d \<and> \<not> directWill d) \<and> \<not> (\<forall> d. otherVow d \<longrightarrow> directWill d)"
  by (rule direction_of_voluntary_acts_can_leave_a_distinct_matter_for_the_vows_concerning_sensible_appetite[where directWill=directWill and otherVow=otherVow and attachment=attachment, OF assms])

lemma honor_accorded_on_account_of_virtue_and_honor_accorded_for_exterior_excellence_have_different_grounds:
  fixes forVirtue forStation renounced :: "'h \<Rightarrow> bool"
    and esteem rank :: "'h"
  assumes "forVirtue esteem"
    "forStation rank"
    "\<forall> h. forStation h \<longrightarrow> renounced h"
    "\<forall> h. forVirtue h \<longrightarrow> \<not> renounced h"
  shows "renounced rank \<and> \<not> renounced esteem \<and> \<not> (\<forall> h. renounced h)"
  using assms by blast

lemma the_renunciation_of_secular_preeminence_leaves_room_for_honor_due_to_the_virtue_sought_in_religion:
  fixes forVirtue forStation renounced :: "'h \<Rightarrow> bool"
    and esteem rank :: "'h"
  assumes "forVirtue esteem"
    "forStation rank"
    "\<forall> h. forStation h \<longrightarrow> renounced h"
    "\<forall> h. forVirtue h \<longrightarrow> \<not> renounced h"
  shows "renounced rank \<and> \<not> renounced esteem \<and> \<not> (\<forall> h. renounced h)"
  by (rule honor_accorded_on_account_of_virtue_and_honor_accorded_for_exterior_excellence_have_different_grounds[where forVirtue=forVirtue and forStation=forStation and renounced=renounced and esteem=esteem and rank=rank, OF assms])

lemma the_canonical_rule_names_chastity_and_renunciation_of_property_as_together_annexed_to_monastic_profession:
  fixes annexed :: "'v \<Rightarrow> bool"
    and chastity poverty :: "'v"
  assumes "annexed chastity"
    "annexed poverty"
    "chastity \<noteq> poverty"
  shows "\<exists> a b. annexed a \<and> annexed b \<and> a \<noteq> b"
  using assms by blast

end
