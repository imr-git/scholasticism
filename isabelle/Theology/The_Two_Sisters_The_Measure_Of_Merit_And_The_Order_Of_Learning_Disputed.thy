theory The_Two_Sisters_The_Measure_Of_Merit_And_The_Order_Of_Learning_Disputed
  imports Precedence_Of_The_Two_Lives The_Moral_Act_The_Teachers_Hearer_And_The_Future_Exercise_Of_Justice_Disputed
begin

datatype sisters_part = HospitalityPart | HearingPart
fun enduring_part :: "sisters_part \<Rightarrow> bool" where
 "enduring_part HospitalityPart = False" | "enduring_part HearingPart = True"
definition greater_by_permanence where
 "greater_by_permanence a b \<longleftrightarrow> enduring_part a \<and> \<not> enduring_part b"
lemma the_rank_of_a_prelate_can_establish_an_order_of_lives_only_with_a_rule_transferring_rank_to_the_work:
  fixes attends :: "'p \<Rightarrow> 'l \<Rightarrow> bool"
    and ranks :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and prelate :: "'p"
    and action contemplation :: "'l"
  assumes "attends prelate action"
    "\<forall> l. attends prelate l \<longrightarrow> ranks l contemplation"
  shows "ranks action contemplation"
  using assms by blast

lemma gregorys_requirement_that_a_ruler_contemplate_blocks_the_identification_of_office_with_action_alone:
  fixes attends :: "'p \<Rightarrow> 'l \<Rightarrow> bool"
    and prelate :: "'p"
    and action contemplation :: "'l"
  assumes "attends prelate action \<and> attends prelate contemplation"
    "action \<noteq> contemplation"
  shows "\<not> (\<forall> l. attends prelate l \<longrightarrow> l = action)"
  using assms by blast

lemma the_order_to_moses_supports_a_claim_of_superiority_only_if_the_command_governs_contemplation_itself:
  fixes issues :: "'l \<Rightarrow> 'd \<Rightarrow> bool"
    and controls :: "'d \<Rightarrow> 'l \<Rightarrow> bool"
    and ranks :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and action contemplation :: "'l"
    and charge :: "'d"
  assumes "issues action charge"
    "controls charge contemplation"
    "\<forall> x d y. issues x d \<longrightarrow> controls d y \<longrightarrow> ranks x y"
  shows "ranks action contemplation"
  using assms by blast

lemma commanding_an_outward_preparation_can_serve_an_end_while_leaving_the_act_of_contemplation_free:
  fixes commanded prepares :: "'a \<Rightarrow> bool"
    and approach contemplation :: "'a"
  assumes "commanded approach \<and> prepares approach"
    "\<not> commanded contemplation"
  shows "(\<exists> a. commanded a \<and> prepares a) \<and> approach \<noteq> contemplation"
  using assms by metis

lemma a_transfer_to_urgent_ministry_can_reverse_the_practical_choice_even_if_contemplation_has_priority_in_itself:
  fixes higher :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and preferIn :: "'c \<Rightarrow> 'l \<Rightarrow> 'l \<Rightarrow> bool"
    and contemplation ministry :: "'l"
    and urgent :: "'c"
  assumes "higher contemplation ministry"
    "preferIn urgent ministry contemplation"
    "\<forall> c a d. preferIn c a d \<longrightarrow> \<not> preferIn c d a"
  shows "higher contemplation ministry \<and> \<not> (\<forall> c. preferIn c contemplation ministry)"
  by (rule priority_in_itself_is_compatible_with_a_different_choice_under_urgent_need[where betterInItself=higher and preferableIn=preferIn and contemplation=contemplation and service=ministry and necessity=urgent, OF assms])

lemma augustines_imposed_burden_adds_a_ministry_to_a_life_that_retains_time_for_truth:
  fixes before after :: "'a \<Rightarrow> bool"
    and contemplation office :: "'a"
  assumes "before contemplation \<and> \<not> before office"
    "\<forall> a. before a \<longrightarrow> after a"
    "after office"
  shows "after contemplation \<and> after office \<and> \<not> (\<forall> a. after a \<longrightarrow> before a)"
  using assms by blast

lemma marys_good_part_can_be_ranked_by_its_permanence_while_the_goodness_of_both_parts_alone_gives_no_strict_order:
  "greater_by_permanence HearingPart HospitalityPart \<and>
  (\<exists>good :: sisters_part \<Rightarrow> bool. \<exists>higher :: sisters_part \<Rightarrow> sisters_part \<Rightarrow> bool.
       (\<forall>p. good p) \<and> (\<forall>p. \<not>higher p p) \<and> \<not>higher HearingPart HospitalityPart)"
proof
  show "greater_by_permanence HearingPart HospitalityPart" by (simp add: greater_by_permanence_def)
  show "\<exists>good :: sisters_part \<Rightarrow> bool. \<exists>higher :: sisters_part \<Rightarrow> sisters_part \<Rightarrow> bool.
      (\<forall>p. good p) \<and> (\<forall>p. \<not>higher p p) \<and> \<not>higher HearingPart HospitalityPart"
    by (intro exI[where x="\<lambda>_. True"] exI[where x="\<lambda>_ _. False"]) simp
qed

lemma pauls_association_of_labor_and_reward_does_not_identify_every_kind_of_reward_with_the_return_for_toil:
  fixes toils loved rewarded :: "'a \<Rightarrow> bool"
    and work rest :: "'a"
  assumes "toils work \<and> (loved rest \<and> \<not> toils rest)"
    "\<forall> a. toils a \<longrightarrow> rewarded a"
    "\<forall> a. loved a \<longrightarrow> rewarded a"
  shows "rewarded work \<and> rewarded rest \<and> \<not> (\<forall> a. rewarded a \<longrightarrow> toils a)"
  using assms by blast

lemma exterior_labor_as_a_sign_of_charity_and_as_an_occasion_of_accidental_reward_has_two_different_uses:
  fixes charity toil essential extra :: "'a \<Rightarrow> bool"
    and rest :: "'a"
  assumes "charity rest \<and> \<not> toil rest"
    "\<forall> a. charity a \<longrightarrow> essential a"
    "\<forall> a. extra a \<longrightarrow> toil a"
  shows "essential rest \<and> \<not> extra rest"
  using assms by blast

lemma augustines_figure_of_john_distinguishes_a_contemplation_begun_now_from_its_perfection_at_the_coming:
  fixes contemplation perfect growth :: "'t \<Rightarrow> bool"
    and here future :: "'t"
  assumes "contemplation here \<and> growth here"
    "contemplation future \<and> perfect future"
    "\<forall> t. perfect t \<longrightarrow> \<not> growth t"
  shows "\<not> perfect here \<and> \<not> growth future \<and> \<not> (\<forall> t. contemplation t \<longrightarrow> perfect t)"
  using assms by blast

lemma there_is_room_for_present_merit_while_the_charitable_exercise_of_contemplation_can_still_grow:
  fixes grows loves merits perfect :: "'t \<Rightarrow> bool"
    and here there :: "'t"
  assumes "grows here \<and> loves here"
    "\<forall> t. grows t \<longrightarrow> loves t \<longrightarrow> merits t"
    "perfect there"
    "\<forall> t. perfect t \<longrightarrow> \<not> grows t"
  shows "merits here \<and> \<not> grows there"
  using assms by blast

lemma gregorys_zeal_for_souls_names_what_one_offers_without_specifying_every_operation_by_which_it_is_offered:
  fixes zeal outward :: "'a \<Rightarrow> bool"
    and ministry contemplativeDirection :: "'a"
  assumes "zeal ministry \<and> outward ministry"
    "zeal contemplativeDirection \<and> \<not> outward contemplativeDirection"
  shows "zeal ministry \<and> \<not> (\<forall> a. zeal a \<longrightarrow> outward a)"
  using assms by blast

lemma valuing_the_good_of_a_soul_over_exterior_gifts_does_not_rank_every_ministry_above_contemplation:
  fixes closer preferred :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and direction gift outwardWork :: "'a"
  assumes "closer direction gift"
    "\<forall> a b. closer a b \<longrightarrow> preferred a b"
    "\<not> preferred outwardWork direction"
  shows "preferred direction gift \<and> \<not> (\<forall> a. preferred a gift \<longrightarrow> preferred outwardWork a)"
  using assms by blast

lemma gregorys_ranking_of_the_two_kinds_of_merit_leaves_open_the_case_of_a_minister_with_greater_charity:
  fixes kind :: "'p \<Rightarrow> 'k"
    and rank :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and greaterLove merit :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and minister student :: "'p"
  assumes "rank (kind student) (kind minister)"
    "greaterLove minister student"
    "\<forall> a b. greaterLove a b \<longrightarrow> merit a b"
  shows "rank (kind student) (kind minister) \<and> merit minister student"
  by (rule comparison_by_kind_does_not_determine_each_individuals_merit[where kind=kind and higherKind=rank and greaterCharity=greaterLove and greaterMerit=merit and minister=minister and contemplative=student, OF assms])

lemma marthas_divided_attention_excludes_the_quiet_needed_for_contemplation_while_that_attention_is_divided:
  fixes distracted quiet contemplating :: "'t \<Rightarrow> bool"
    and now :: "'t"
  assumes "distracted now"
    "\<forall> t. distracted t \<longrightarrow> \<not> quiet t"
    "\<forall> t. contemplating t \<longrightarrow> quiet t"
  shows "\<not> contemplating now"
  using assms by blast

lemma gregorys_image_of_leahs_dim_eyes_concerns_clarity_during_an_occupation:
  fixes clear fruitful sees :: "'t \<Rightarrow> bool"
    and atWork :: "'t"
  assumes "\<not> clear atWork \<and> fruitful atWork"
    "\<forall> t. sees t \<longrightarrow> clear t"
  shows "\<not> sees atWork \<and> fruitful atWork"
  using assms by blast

lemma exclusive_attention_to_many_things_and_to_one_thing_cannot_each_be_the_same_current_focus:
  fixes many single service contemplation :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. service t \<longrightarrow> many t"
    "\<forall> t. contemplation t \<longrightarrow> single t"
    "\<forall> t. many t \<longrightarrow> \<not> single t"
  shows "\<forall> t. service t \<longrightarrow> \<not> contemplation t"
  using assms by blast

lemma gregorys_trial_in_outward_work_can_prepare_the_person_who_seeks_quiet_attention:
  fixes active quiets removes prepares :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "active practice"
    "quiets practice"
    "\<forall> a. quiets a \<longrightarrow> removes a"
    "\<forall> a. removes a \<longrightarrow> prepares a"
  shows "active practice \<and> prepares practice"
  by (rule an_active_work_can_prepare_for_contemplation_without_losing_its_own_kind_of_immediate_effect[where active=active and quiets=quiets and removes=removes and prepares=prepares and work=practice, OF assms])

lemma the_collected_reply_grants_the_objections_about_present_occupation_and_preserves_the_later_effect_of_moderated_passions:
  fixes engaged contemplates regulated :: "'t \<Rightarrow> bool"
    and now later :: "'t"
  assumes "engaged now"
    "\<forall> t. engaged t \<longrightarrow> \<not> contemplates t"
    "regulated later"
  shows "\<not> contemplates now \<and> regulated later"
  by (rule exercise_of_service_can_prepare_later_contemplation_while_occupying_present_attention[where occupied=engaged and contemplating=contemplates and dispositionsImproved=regulated and now=now and later=later, OF assms])

lemma the_order_in_which_love_of_god_gives_a_reason_for_loving_the_neighbor_can_determine_an_order_of_ends:
  fixes reasonFor orders :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and loveGod loveNeighbor :: "'l"
  assumes "reasonFor loveGod loveNeighbor"
    "\<forall> a d. reasonFor a d \<longrightarrow> orders a d"
  shows "orders loveGod loveNeighbor"
  using assms by blast

lemma good_works_required_of_everyone_can_precede_the_act_of_contemplation_proper_to_the_perfect:
  fixes reaches works contemplates :: "'p \<Rightarrow> bool"
    and neighbor :: "'p"
  assumes "reaches neighbor \<and> \<not> contemplates neighbor"
    "\<forall> p. reaches p \<longrightarrow> works p"
  shows "works neighbor \<and> \<not> (\<forall> p. reaches p \<longrightarrow> contemplates p)"
  using assms by blast

lemma gregorys_return_to_action_need_not_reverse_the_order_by_which_the_contemplative_life_was_acquired:
  "precedes_in_acquisition Active_Life Contemplative_Life \<and>
   precedes_in_direction Contemplative_Life Active_Life \<and>
   \<not>(\<forall>a b. precedes_in_acquisition a b \<longrightarrow> precedes_in_direction a b)"
proof -
  have f: "precedes_in_acquisition Active_Life Contemplative_Life"
    and r: "precedes_in_direction Contemplative_Life Active_Life"
    using priority_in_acquisition_and_priority_in_direction_can_run_opposite_ways by blast+
  have "\<not>precedes_in_direction Active_Life Contemplative_Life" by (simp add: precedes_in_direction_def)
  with f r show ?thesis by blast
qed

lemma the_practice_that_acquires_a_habit_and_the_habit_that_directs_later_practice_exemplify_two_orders:
  "\<exists>a b. precedes_in_acquisition a b \<and> \<not>precedes_in_direction a b"
  using gregorys_return_to_action_need_not_reverse_the_order_by_which_the_contemplative_life_was_acquired by blast

lemma different_aptitudes_can_make_the_same_assignment_harmful_to_one_person_and_beneficial_to_another:
  fixes benefits harmed :: "'p \<Rightarrow> bool"
    and restless quietPerson :: "'p"
  assumes "benefits restless"
    "harmed quietPerson"
    "\<forall> p. harmed p \<longrightarrow> \<not> benefits p"
  shows "restless \<noteq> quietPerson \<and> \<not> (\<forall> p. benefits p)"
  using assms by metis

lemma natural_aptitude_and_the_effect_of_training_leave_open_two_different_routes_to_preparation:
  fixes movedByLove restrained practiced prepared :: "'p \<Rightarrow> bool"
    and quietPerson restless :: "'p"
  assumes "movedByLove quietPerson"
    "restrained restless"
    "\<forall> p. movedByLove p \<longrightarrow> practiced p"
    "\<forall> p. restrained p \<longrightarrow> practiced p"
    "\<forall> p. practiced p \<longrightarrow> prepared p"
  shows "prepared quietPerson \<and> prepared restless"
  using assms by blast

lemma gregorys_temporal_priority_follows_when_a_person_reaches_contemplation_through_a_prior_good_work:
  fixes earlier prepares :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and work attainment :: "'t"
  assumes "prepares work attainment"
    "\<forall> t u. prepares t u \<longrightarrow> earlier t u"
    "\<forall> t u. earlier t u \<longrightarrow> \<not> earlier u t"
  shows "earlier work attainment \<and> \<not> earlier attainment work"
  using assms by blast

end
