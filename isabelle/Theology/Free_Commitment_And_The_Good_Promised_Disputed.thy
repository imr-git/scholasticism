theory Free_Commitment_And_The_Good_Promised_Disputed
  imports Deliberation_Promise_And_The_Scope_Of_A_Vow_Disputed Lombard_Separated_Spouses_Status_And_Vows_Arguments
begin

lemma the_liberty_objection_treats_self_imposed_necessity_as_a_loss_of_the_good_of_freedom:
  fixes bindsFutureChoice preservesFreedom :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "bindsFutureChoice vow"
    "\<forall> a. bindsFutureChoice a \<longrightarrow> \<not> preservesFreedom a"
  shows "\<not> preservesFreedom vow"
  using assms by blast

lemma a_vow_can_render_a_later_abandonment_wrong_although_the_person_could_have_omitted_the_act_before_promising:
  fixes before after :: "'s"
    and underVow omissionPermitted :: "'s \<Rightarrow> bool"
  assumes "omissionPermitted before"
    "underVow after"
    "\<forall> s. underVow s \<longrightarrow> \<not> omissionPermitted s"
  shows "\<not> omissionPermitted after \<and> before \<noteq> after \<and> \<not> (\<forall> s t. omissionPermitted s \<longrightarrow> omissionPermitted t)"
  using assms by (rule the_prior_vow_can_change_the_licitness_of_an_act_previously_open_to_the_person)

lemma silence_about_a_vow_in_an_exemplary_life_rules_out_every_fitting_vow_only_under_an_exhaustive_rule_of_imitation:
  fixes expresslyRecorded fittingForImitation :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "\<not> expresslyRecorded vow"
    "\<forall> a. fittingForImitation a \<longrightarrow> expresslyRecorded a"
  shows "\<not> fittingForImitation vow"
  using assms by blast

lemma the_psalms_counsel_to_vow_and_pay_supplies_an_authorized_instance_of_vowing:
  fixes commendedByPsalm fitting :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "commendedByPsalm vow"
    "\<forall> a. commendedByPsalm a \<longrightarrow> fitting a"
  shows "\<exists> a. commendedByPsalm a \<and> fitting a"
  using assms by blast

lemma a_will_confirmed_in_good_can_preserve_freedom_under_a_description_distinct_from_openness_to_sin:
  fixes free canSin :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "free blessed"
    "\<not> canSin blessed"
  shows "\<not> (\<forall> p. free p \<longrightarrow> canSin p)"
  using assms by blast

lemma danger_arising_from_abandoning_an_undertaking_does_not_make_the_undertaking_itself_intrinsically_dangerous:
  fixes dangerousInItself dangerUponFailure fitting :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "dangerUponFailure undertaking"
    "\<not> dangerousInItself undertaking"
    "fitting undertaking"
  shows "(\<exists> a. dangerUponFailure a \<and> fitting a) \<and> \<not> (\<forall> a. dangerUponFailure a \<longrightarrow> dangerousInItself a)"
  using assms by blast

lemma the_christological_reply_distinguishes_a_will_already_confirmed_from_one_steadied_by_a_promise:
  fixes confirmed needsSteadying :: "'p \<Rightarrow> bool"
    and christ pilgrim :: "'p"
  assumes "confirmed christ"
    "\<forall> p. confirmed p \<longrightarrow> \<not> needsSteadying p"
    "needsSteadying pilgrim"
  shows "\<not> needsSteadying christ \<and> \<not> (\<forall> p. \<not> needsSteadying p)"
  using assms by blast

lemma the_objector_assumes_the_virtue_eliciting_the_deed_must_also_elicit_every_promise_to_do_it:
  fixes promiseVirtue deedVirtue :: "'a \<Rightarrow> 'v"
    and vow :: "'a"
    and abstinence :: "'v"
  assumes "deedVirtue vow = abstinence"
    "\<forall> a. promiseVirtue a = deedVirtue a"
  shows "promiseVirtue vow = abstinence"
  using assms by metis

lemma the_objection_from_a_deed_not_yet_done_identifies_all_offering_with_finished_performance:
  fixes completedDeed offersSomething :: "'a \<Rightarrow> bool"
    and promise :: "'a"
  assumes "\<not> completedDeed promise"
    "\<forall> a. offersSomething a \<longrightarrow> completedDeed a"
  shows "\<not> offersSomething promise"
  using assms by blast

lemma the_objection_regarding_a_superior_treats_the_institutional_recipient_as_the_final_addressee_of_the_vow:
  fixes immediatePromiseTo finalVowTo :: "'a \<Rightarrow> 'p"
    and profession :: "'a"
    and superior :: "'p"
  assumes "immediatePromiseTo profession = superior"
    "\<forall> a. finalVowTo a = immediatePromiseTo a"
  shows "finalVowTo profession = superior"
  using assms by metis

lemma isaiah_places_vows_to_the_lord_among_acts_of_worship:
  fixes vowedToLord includedInWorship :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "vowedToLord vow"
    "\<forall> a. vowedToLord a \<longrightarrow> includedInWorship a"
  shows "\<exists> a. vowedToLord a \<and> includedInWorship a"
  using assms by blast

lemma promising_an_act_of_another_virtue_to_god_can_itself_belong_to_religion:
  fixes promisedToGod orderedToDivineService actOfReligion :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "promisedToGod vow"
    "\<forall> a. promisedToGod a \<longrightarrow> orderedToDivineService a"
    "\<forall> a. orderedToDivineService a \<longrightarrow> actOfReligion a"
  shows "actOfReligion vow"
  using assms by (rule vowing_refers_a_promised_work_to_divine_service)

lemma self_obligation_can_already_be_present_in_a_promise_while_the_actual_gift_remains_future:
  fixes promises boundToGive hasDelivered :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "promises undertaking"
    "\<forall> a. promises a \<longrightarrow> boundToGive a"
    "\<not> hasDelivered undertaking"
  shows "boundToGive undertaking \<and> \<not> hasDelivered undertaking"
  using assms by blast

lemma a_vow_to_god_can_have_as_its_object_the_fulfillment_of_a_promise_made_to_a_superior:
  fixes promisesTo vowsTo :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and profession :: "'a"
    and superior god :: "'p"
  assumes "promisesTo profession superior"
    "vowsTo profession god"
    "superior \<noteq> god"
  shows "\<exists> a p q. promisesTo a p \<and> vowsTo a q \<and> p \<noteq> q"
  using assms by blast

lemma the_prosper_objection_requires_self_binding_to_have_the_same_effect_on_willingness_as_coercion:
  fixes freelyVowed compelled performedWillingly :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "freelyVowed deed"
    "\<forall> a. freelyVowed a \<longrightarrow> compelled a"
    "\<forall> a. compelled a \<longrightarrow> \<not> performedWillingly a"
  shows "\<not> performedWillingly deed"
  using assms by blast

lemma the_argument_from_the_cheerful_giver_requires_all_fulfillment_under_vow_to_involve_sorrow:
  fixes vowed sorrowful :: "'a \<Rightarrow> bool"
    and reluctant joyful :: "'a"
  assumes "vowed reluctant"
    "sorrowful reluctant"
    "vowed joyful"
    "\<not> sorrowful joyful"
  shows "(\<exists> a. vowed a \<and> sorrowful a) \<and> \<not> (\<forall> a. vowed a \<longrightarrow> sorrowful a)"
  using assms by blast

lemma present_performance_fixes_the_present_deed_without_settling_the_agents_future_choices:
  fixes firmForThisAct boundForFuture :: "'t \<Rightarrow> bool"
    and present :: "'t"
  assumes "firmForThisAct present"
    "\<not> boundForFuture present"
  shows "\<not> (\<forall> t. firmForThisAct t \<longrightarrow> boundForFuture t)"
  using assms by blast

lemma vowing_and_paying_can_fulfill_two_distinct_counsels_in_the_psalm_gloss:
  fixes counselOfVowing counselOfDoing :: "'a \<Rightarrow> bool"
    and undertaking work :: "'a"
  assumes "counselOfVowing undertaking"
    "counselOfDoing work"
    "undertaking \<noteq> work"
  shows "\<exists> a b. counselOfVowing a \<and> counselOfDoing b \<and> a \<noteq> b"
  using assms by blast

lemma a_vow_freely_made_can_confirm_the_will_even_though_externally_compelled_performance_would_be_unwilling:
  fixes freelyVowed steadiesWill compelledFromOutside :: "'a \<Rightarrow> bool"
    and vow :: "'a"
  assumes "freelyVowed vow"
    "\<forall> a. freelyVowed a \<longrightarrow> steadiesWill a"
    "\<not> compelledFromOutside vow"
  shows "steadiesWill vow \<and> \<not> compelledFromOutside vow"
  using assms by blast

lemma reluctance_about_the_material_deed_can_coexist_with_a_willing_intention_to_keep_ones_promise:
  fixes reluctantAboutDeed intendsKeepingVow :: "'a \<Rightarrow> bool"
    and observance :: "'a"
  assumes "reluctantAboutDeed observance"
    "intendsKeepingVow observance"
  shows "\<not> (\<forall> a. reluctantAboutDeed a \<longrightarrow> \<not> intendsKeepingVow a)"
  using assms by blast

lemma one_performance_can_be_finished_today_without_committing_the_agent_to_the_same_work_tomorrow:
  fixes performs boundOnOccasion :: "'t \<Rightarrow> bool"
    and present future :: "'t"
  assumes "performs present"
    "\<not> boundOnOccasion future"
  shows "(\<exists> t. performs t) \<and> \<not> (\<forall> t. boundOnOccasion t)"
  using assms by blast

end
