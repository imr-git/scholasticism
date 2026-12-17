theory The_Common_Good_And_Possibility_With_Assistance
  imports Lombard_Avoidability_And_Original_Virtue_Arguments Aquinas_ImageAndInnocence Aquinas_TheUniversalGoodFriendshipAndTheTwoCities The_Light_Of_The_Mind_And_The_Beginning_Of_Deliberation
begin

lemma love_of_god_above_all_would_always_require_infused_charity_if_the_act_were_exclusive_to_charity_in_every_respect:
  fixes lovesAbove hasCharity receivesGift :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. lovesAbove p \<longrightarrow> hasCharity p"
    "\<forall> p. hasCharity p \<longrightarrow> receivesGift p"
  shows "\<forall> p. lovesAbove p \<longrightarrow> receivesGift p"
  using assms by blast

lemma the_natural_and_charitable_acts_can_have_the_same_divine_object_under_distinct_reasons_for_loving:
  fixes naturalLove charity :: "'a"
    and god :: "'p"
    and source beatitude :: "'r"
    and objectOf :: "'a \<Rightarrow> 'p"
    and reasonOf :: "'a \<Rightarrow> 'r"
  assumes "objectOf naturalLove = god \<and> objectOf charity = god"
    "reasonOf naturalLove = source \<and> reasonOf charity = beatitude"
    "source \<noteq> beatitude"
  shows "objectOf naturalLove = objectOf charity \<and> naturalLove \<noteq> charity"
  using assms by metis

lemma aiming_at_an_object_above_ones_nature_entails_an_act_beyond_ones_power_only_if_the_two_orders_always_agree:
  fixes love :: "'a"
    and god :: "'obj"
    and tendsTo :: "'a \<Rightarrow> 'obj \<Rightarrow> bool"
    and higher :: "'obj \<Rightarrow> bool"
    and exceedsPower :: "'a \<Rightarrow> bool"
  assumes "tendsTo love god \<and> higher god"
    "\<forall> a obj. tendsTo a obj \<longrightarrow> higher obj \<longrightarrow> exceedsPower a"
  shows "exceedsPower love"
  using assms by blast

lemma natural_knowledge_of_some_truth_about_god_distinguishes_the_dignity_of_the_object_from_the_proportion_of_the_act:
  fixes knowledge :: "'a"
    and god :: "'obj"
    and ofObject :: "'a \<Rightarrow> 'obj \<Rightarrow> bool"
    and above :: "'obj \<Rightarrow> bool"
    and exceeds :: "'a \<Rightarrow> bool"
  assumes "ofObject knowledge god \<and> above god \<and> \<not> exceeds knowledge"
  shows "\<not> (\<forall> a obj. ofObject a obj \<longrightarrow> above obj \<longrightarrow> exceeds a)"
  using assms by blast

lemma the_superfluity_objection_depends_on_identifying_every_sense_of_highest_love_with_the_graced_one:
  fixes person :: "'p"
    and naturalPreference giftAddsNothing :: "'p \<Rightarrow> bool"
  assumes "\<not> giftAddsNothing person"
    "\<forall> p. naturalPreference p \<longrightarrow> giftAddsNothing p"
  shows "\<not> naturalPreference person"
  using assms by blast

lemma priority_in_the_order_of_objects_can_be_present_even_where_the_beatifying_reason_and_mode_of_charity_are_absent:
  fixes naturalAct :: "'a"
    and preferredObject beatifyingReason highestCharitableMode :: "'a \<Rightarrow> bool"
  assumes "preferredObject naturalAct"
    "\<not> beatifyingReason naturalAct"
    "\<forall> a. highestCharitableMode a \<longrightarrow> beatifyingReason a"
  shows "preferredObject naturalAct \<and> \<not> highestCharitableMode naturalAct"
  using assms by blast

lemma the_view_reported_about_adams_initial_gifts_is_distinct_from_the_inference_about_the_order_of_his_love:
  fixes adam :: "'p"
    and completeOrder naturallySufficient grace innocent lovesLessOrEqually lovesAbove :: "'p \<Rightarrow> bool"
  assumes "completeOrder adam"
    "\<not> naturallySufficient adam"
    "\<forall> x. completeOrder x \<longrightarrow> naturallySufficient x \<or> grace x"
    "innocent adam"
    "\<forall> p. innocent p \<longrightarrow> \<not> lovesLessOrEqually p"
    "\<forall> p. lovesLessOrEqually p \<or> lovesAbove p"
  shows "grace adam \<and> lovesAbove adam"
proof -
  note gift = original_subordination_requires_a_supernatural_gift[where adam=adam and completeOrder=completeOrder and naturallySufficient=naturallySufficient and grace=grace, OF assms(1-3)]
  from gift assms(4-6) show ?thesis by blast
qed

lemma the_order_of_a_part_to_universal_good_gives_priority_to_the_divine_good_while_the_wounded_preference_for_private_good_needs_healing:
  fixes whole wounded god :: "'p"
    and universal :: "'g"
    and privateGood :: "'p \<Rightarrow> 'g"
    and participates :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and belongs :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and prefers :: "'p \<Rightarrow> 'g \<Rightarrow> 'g \<Rightarrow> bool"
    and privateFirst healed lovesAbove :: "'p \<Rightarrow> bool"
  assumes "participates whole universal"
    "belongs universal god"
    "\<forall> p g. participates p g \<longrightarrow> belongs g god \<longrightarrow> prefers p g (privateGood p)"
    "\<forall> p g k. prefers p g k \<longrightarrow> \<not> prefers p k g"
    "privateFirst wounded"
    "\<forall> p. privateFirst p \<longrightarrow> lovesAbove p \<longrightarrow> healed p"
    "\<not> healed wounded"
  shows "(prefers whole universal (privateGood whole) \<and> \<not> prefers whole (privateGood whole) universal) \<and> \<not> lovesAbove wounded"
proof -
  note order = participation_in_the_universal_good_makes_the_private_good_an_inferior_term_of_preference_without_making_the_creature_a_part_of_god[where angel=whole and god=god and universal=universal and privateGood=privateGood and embracedBy=participates and own=belongs and prefers=prefers, OF assms(1-4)]
  note obstacle = preference_for_private_good_impedes_natural_love_of_god_above_self[where privateFirst=privateFirst and healed=healed and lovesGodAboveSelf=lovesAbove and a=wounded, OF assms(5-7)]
  from order obstacle show ?thesis by blast
qed

lemma pauls_description_of_gentiles_doing_the_law_by_nature_excludes_grace_only_if_the_natural_act_has_no_assistance:
  fixes gentile :: "'p"
    and lacksWritten doesNaturally actsUnaided :: "'p \<Rightarrow> bool"
  assumes "lacksWritten gentile \<and> doesNaturally gentile"
    "\<forall> p. doesNaturally p \<longrightarrow> actsUnaided p"
  shows "lacksWritten gentile \<and> actsUnaided gentile"
  using assms by blast

lemma the_spirit_can_restore_the_natural_image_so_that_an_act_called_natural_is_also_an_act_of_aided_nature:
  fixes gentile :: "'p"
    and restored actsByNature assisted :: "'p \<Rightarrow> bool"
  assumes "restored gentile"
    "\<forall> p. restored p \<longrightarrow> actsByNature p"
    "\<forall> p. restored p \<longrightarrow> assisted p"
  shows "(actsByNature gentile \<and> assisted gentile) \<and> \<not> (\<forall> p. actsByNature p \<longrightarrow> \<not> assisted p)"
  using assms by blast

lemma a_command_possible_for_each_person_is_still_distinct_from_a_command_possible_for_each_without_assistance:
  fixes agent :: "'p"
    and command :: "'c"
    and canDo canDoUnaided :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "\<forall> p c. canDo p c"
    "\<not> canDoUnaided agent command"
  shows "(\<forall> p c. canDo p c) \<and> \<not> (\<forall> p c. canDo p c \<longrightarrow> canDoUnaided p c)"
  using assms by blast

lemma the_possibility_of_an_assisted_observance_and_the_impossibility_of_its_unaided_fulfillment_leave_the_command_possible:
  fixes possible observes aided :: "'c \<Rightarrow> bool"
  assumes "\<exists> c. possible c \<and> observes c"
    "\<forall> c. possible c \<longrightarrow> observes c \<longrightarrow> aided c"
  shows "(\<exists> c. possible c \<and> observes c \<and> aided c) \<and> \<not> (\<exists> c. possible c \<and> observes c \<and> \<not> aided c)"
by (rule avoidability_with_aid_does_not_entail_avoidability_without_aid[where possible=possible and avoids=observes and aided=aided, OF assms])

lemma unaided_observance_of_the_greatest_command_would_cover_all_the_others_only_with_a_downward_transfer_across_commands:
  fixes love :: "'c"
    and lowerOrEqual :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and canUnaided :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. lowerOrEqual c love"
    "canUnaided love"
    "\<forall> c d. lowerOrEqual c d \<longrightarrow> canUnaided d \<longrightarrow> canUnaided c"
  shows "\<forall> c. canUnaided c"
  using assms by blast

lemma commanded_love_as_an_act_of_charity_cannot_be_supplied_by_natural_capacity_alone:
  fixes person :: "'p"
    and keepsInCharity hasCharity receivedGift :: "'p \<Rightarrow> bool"
  assumes "\<not> receivedGift person"
    "\<forall> p. keepsInCharity p \<longrightarrow> hasCharity p"
    "\<forall> p. hasCharity p \<longrightarrow> receivedGift p"
  shows "\<not> keepsInCharity person"
  using assms by blast

lemma augustines_description_in_on_heresies_targets_the_comprehensive_unaided_claim_about_the_commandments:
  fixes agent :: "'p"
    and first other :: "'c"
    and succeedsUnaided :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "succeedsUnaided agent first"
    "\<not> succeedsUnaided agent other"
  shows "(\<exists> c. succeedsUnaided agent c) \<and> \<not> (\<forall> c. succeedsUnaided agent c)"
  using assms by blast

lemma showing_what_ought_to_be_done_and_giving_that_it_be_done_in_love_explain_different_aspects_of_observance:
  fixes outwardAct charitableAct :: "'a"
    and conforms knows performedInLove hasCharity givenGrace :: "'a \<Rightarrow> bool"
  assumes "conforms outwardAct \<and> knows outwardAct \<and> \<not> performedInLove outwardAct"
    "conforms charitableAct \<and> performedInLove charitableAct"
    "\<forall> a. performedInLove a \<longrightarrow> hasCharity a"
    "\<forall> a. hasCharity a \<longrightarrow> givenGrace a"
  shows "(conforms charitableAct \<and> givenGrace charitableAct) \<and> \<not> (\<forall> a. conforms a \<longrightarrow> knows a \<longrightarrow> performedInLove a) \<and> outwardAct \<noteq> charitableAct"
proof -
  note graced = fulfilling_a_command_in_charity_requires_grace[where outward=conforms and meetsInCharity=performedInLove and hasCharity=hasCharity and grace=givenGrace and a=charitableAct, OF conjunct1[OF assms(2)] conjunct2[OF assms(2)] assms(3,4)]
  from graced assms(1,2) show ?thesis by metis
qed

end
