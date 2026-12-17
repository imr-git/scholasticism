theory Joy_Participation_And_Rest_Disputed
  imports Wholeness_Measure_And_Merit_Disputed Charity_And_Joy Moral_Delight_Effects
begin

lemma the_pilgrims_absence_in_second_corinthians_implies_sorrow_if_absence_is_the_only_relevant_relation:
  fixes loves absentFrom grievesFor :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and pilgrim :: "'p"
    and god :: "'o"
  assumes "loves pilgrim god"
    "absentFrom pilgrim god"
    "\<forall> p x. loves p x \<longrightarrow> absentFrom p x \<longrightarrow> grievesFor p x"
  shows "grievesFor pilgrim god"
  using assms by blast

lemma the_beatitude_of_mourning_gives_a_case_of_sorrow_associated_with_the_path_to_beatitude:
  fixes mourns meritsBeatitude sorrowful :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "mourns act"
    "\<forall> a. mourns a \<longrightarrow> meritsBeatitude a"
    "\<forall> a. mourns a \<longrightarrow> sorrowful a"
  shows "\<exists> a. meritsBeatitude a \<and> sorrowful a"
  using assms by blast

lemma the_objection_from_rejoicing_in_hope_needs_a_unique_cause_of_the_joy_under_consideration:
  fixes givesRiseTo :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and hope charity :: "'h"
    and joy :: "'a"
  assumes "givesRiseTo hope joy"
    "hope \<noteq> charity"
    "\<forall> h k a. givesRiseTo h a \<longrightarrow> givesRiseTo k a \<longrightarrow> h = k"
  shows "\<not> givesRiseTo charity joy"
  using assms by blast

lemma the_two_passages_of_romans_locate_charity_and_joy_in_the_work_of_the_same_spirit:
  fixes gives :: "'d \<Rightarrow> 'e \<Rightarrow> bool"
    and spirit :: "'d"
    and charity joy :: "'e"
  assumes "gives spirit charity"
    "gives spirit joy"
  shows "\<exists> d. gives d charity \<and> gives d joy"
  using assms by blast

lemma absence_of_vision_in_the_pilgrim_does_not_exclude_indwelling_through_grace:
  fixes seesByVision hasIndwelling walksByFaith :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "walksByFaith pilgrim \<and> \<not> seesByVision pilgrim"
    "hasIndwelling pilgrim"
  shows "\<exists> p. walksByFaith p \<and> hasIndwelling p \<and> \<not> seesByVision p"
  using assms by blast

lemma one_love_explains_joy_in_the_good_and_mourning_over_what_opposes_that_good:
  fixes loved rejoices grieves :: "'o \<Rightarrow> bool"
    and opposed :: "'o \<Rightarrow> 'o \<Rightarrow> bool"
    and good obstacle :: "'o"
  assumes "loved good"
    "opposed obstacle good"
    "\<forall> x. loved x \<longrightarrow> rejoices x"
    "\<forall> x y. loved y \<longrightarrow> opposed x y \<longrightarrow> grieves x"
  shows "rejoices good \<and> grieves obstacle"
  using assms by blast

lemma hope_of_fruition_explains_joy_in_future_participation_while_charity_rejoices_in_divine_goodness_as_it_is:
  fixes rejoices :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and lovedInItself expectsToShare :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and divineGood fruition :: "'g"
  assumes "lovedInItself person divineGood"
    "expectsToShare person fruition"
    "\<forall> p g. lovedInItself p g \<longrightarrow> rejoices p g"
    "\<forall> p g. expectsToShare p g \<longrightarrow> rejoices p g"
  shows "rejoices person divineGood \<and> rejoices person fruition"
  using assms by blast

lemma pauls_two_injunctions_supply_a_neighborly_case_of_shared_joy_and_shared_grief:
  fixes rejoicesWith weepsWith :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and participant joyful distressed :: "'p"
  assumes "rejoicesWith participant joyful"
    "weepsWith participant distressed"
  shows "\<exists> p. (\<exists> q. rejoicesWith p q) \<and> (\<exists> r. weepsWith p r)"
  using assms by blast

lemma gregorys_account_of_repentance_gives_a_case_of_charity_present_with_grief_over_former_faults:
  fixes repentant grievesOverFault hasCharity :: "'p \<Rightarrow> bool"
    and penitent :: "'p"
  assumes "repentant penitent"
    "\<forall> p. repentant p \<longrightarrow> grievesOverFault p"
    "\<forall> p. repentant p \<longrightarrow> hasCharity p"
  shows "\<exists> p. hasCharity p \<and> grievesOverFault p"
  using assms by blast

lemma the_delay_of_union_with_christ_gives_an_object_of_sorrow_to_the_one_who_desires_it:
  fixes seeksUnion mustWait grievesDelay :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "seeksUnion pilgrim"
    "mustWait pilgrim"
    "\<forall> p. seeksUnion p \<longrightarrow> mustWait p \<longrightarrow> grievesDelay p"
  shows "grievesDelay pilgrim"
  using assms by blast

lemma wisdoms_communion_without_bitterness_bears_on_joy_in_the_divine_good_itself:
  fixes joyInWisdom mingledWithBitterness :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "joyInWisdom act"
    "\<forall> a. joyInWisdom a \<longrightarrow> \<not> mingledWithBitterness a"
  shows "\<not> mingledWithBitterness act"
  using assms by blast

lemma an_affliction_of_a_neighbor_supplies_an_impediment_to_participation_over_which_charity_grieves:
  fixes suffersEvil obstructedParticipation grievesForNeighbor :: "'p \<Rightarrow> bool"
    and neighbor :: "'p"
  assumes "suffersEvil neighbor"
    "\<forall> p. suffersEvil p \<longrightarrow> obstructedParticipation p"
    "\<forall> p. obstructedParticipation p \<longrightarrow> grievesForNeighbor p"
  shows "grievesForNeighbor neighbor"
  using assms by blast

lemma isaiahs_separation_explains_repentant_sorrow_without_removing_joy_in_divine_goodness:
  fixes rejoicesInGod committedFault obstructed sorrowForObstacle :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "rejoicesInGod person"
    "committedFault person"
    "\<forall> p. committedFault p \<longrightarrow> obstructed p"
    "\<forall> p. obstructed p \<longrightarrow> sorrowForObstacle p"
  shows "rejoicesInGod person \<and> sorrowForObstacle person"
proof (rule joy_in_divine_goodness_and_sorrow_at_impaired_participation_can_coexist[where obstructedParticipation=obstructed])
  show "rejoicesInGod person" using assms(1) .
  show "obstructed person" using assms(2,3) by blast
  show "\<forall>p. obstructed p \<longrightarrow> sorrowForObstacle p" using assms(4) .
qed

lemma present_enjoyment_and_desire_for_completed_participation_can_coexist_during_a_pilgrimage:
  fixes enjoys has wants :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and completes :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and pilgrim :: "'p"
    and presentShare fullShare :: "'g"
  assumes "enjoys pilgrim presentShare"
    "completes fullShare presentShare"
    "\<not> has pilgrim fullShare"
    "\<forall> p g h. enjoys p g \<longrightarrow> completes h g \<longrightarrow> \<not> has p h \<longrightarrow> wants p h"
  shows "enjoys pilgrim presentShare \<and> wants pilgrim fullShare"
  using assms by (rule pleasure_in_a_part_can_prompt_desire_for_the_rest)

lemma finite_joy_cannot_be_full_if_fullness_requires_the_entire_measure_of_infinite_divine_goodness:
  fixes finite adequateToInfinite fullByObject :: "'a \<Rightarrow> bool"
    and joy :: "'a"
  assumes "finite joy"
    "\<forall> a. finite a \<longrightarrow> \<not> adequateToInfinite a"
    "\<forall> a. fullByObject a \<longrightarrow> adequateToInfinite a"
  shows "\<not> fullByObject joy"
  using assms by blast

lemma if_fullness_were_global_maximality_the_smaller_of_two_joys_would_not_be_full:
  fixes greater :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and full :: "'a \<Rightarrow> bool"
    and one other :: "'a"
  assumes "greater other one"
    "\<forall> a. full a \<longrightarrow> (\<forall> b. \<not> greater b a)"
  shows "\<not> full one"
  using assms by blast

lemma the_argument_from_the_limit_of_comprehension_transfers_an_objective_measure_to_joy:
  fixes comprehendsDivineGood hasFullJoy :: "'p \<Rightarrow> bool"
    and creature :: "'p"
  assumes "\<not> comprehendsDivineGood creature"
    "\<forall> p. hasFullJoy p \<longrightarrow> comprehendsDivineGood p"
  shows "\<not> hasFullJoy creature"
  using assms by blast

lemma johns_promise_supplies_a_recipient_for_whom_joy_can_be_filled:
  fixes promisedFullJoy receivesFullJoy :: "'p \<Rightarrow> bool"
    and disciple :: "'p"
  assumes "promisedFullJoy disciple"
    "\<forall> p. promisedFullJoy p \<longrightarrow> receivesFullJoy p"
  shows "\<exists> p. receivesFullJoy p"
  using assms by blast

lemma excluding_objective_adequacy_leaves_the_recipients_satisfied_desires_intact:
  fixes desires attained :: "'g \<Rightarrow> bool"
    and measuresUpToObject :: "bool"
  assumes "\<forall> g. desires g \<longrightarrow> attained g"
    "\<not> measuresUpToObject"
  shows "\<not> (\<exists> g. desires g \<and> \<not> attained g) \<and> \<not> measuresUpToObject"
proof
  show "\<not> (\<exists>g. desires g \<and> \<not> attained g)"
    using assms(1) by (rule fullness_of_joy_in_the_recipient_requires_no_unsatisfied_desire)
  show "\<not> measuresUpToObject" using assms(2) .
qed

lemma two_unequal_measures_of_joy_can_each_fill_the_recipients_assigned_capacity:
  "\<exists>(capacity :: bool \<Rightarrow> nat) (actual :: bool \<Rightarrow> nat).
     (\<forall>p. actual p = capacity p) \<and> actual False < actual True"
  by (intro exI[where x="\<lambda>p. if p then (2::nat) else 1"]
            exI[where x="\<lambda>p. if p then (2::nat) else 1"]) simp

lemma knowledge_full_for_the_knower_can_fall_short_of_what_is_knowable_in_the_object:
  fixes receivesFullKnowledge exhaustsObject :: "'p \<Rightarrow> bool"
    and disciple :: "'p"
  assumes "receivesFullKnowledge disciple"
    "\<not> exhaustsObject disciple"
  shows "\<not> (\<forall> p. receivesFullKnowledge p \<longrightarrow> exhaustsObject p)"
  using assms by blast

lemma the_objection_from_vicious_sorrows_needs_a_termwise_correspondence_between_vices_and_distinct_virtues:
  fixes vicious :: "'a \<Rightarrow> bool"
    and contraryOf :: "'a \<Rightarrow> 'a"
    and distinctVirtue :: "'a \<Rightarrow> bool"
    and sorrow :: "'a"
  assumes "vicious sorrow"
    "\<forall> a. vicious a \<longrightarrow> distinctVirtue (contraryOf a)"
  shows "distinctVirtue (contraryOf sorrow)"
  using assms by blast

lemma sharing_an_object_description_with_love_and_hope_implies_distinct_virtue_only_on_a_classification_rule:
  fixes concernsGood isVirtue :: "'a \<Rightarrow> bool"
    and hope joy :: "'a"
  assumes "concernsGood hope \<and> concernsGood joy"
    "isVirtue hope"
    "\<forall> a b. concernsGood a \<longrightarrow> concernsGood b \<longrightarrow> isVirtue a \<longrightarrow> isVirtue b"
  shows "isVirtue joy"
  using assms by blast

lemma the_command_to_rejoice_yields_an_act_of_virtue_before_it_yields_any_distinct_habit:
  fixes commanded :: "'a \<Rightarrow> bool"
    and actOf :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and joy :: "'a"
  assumes "commanded joy"
    "\<forall> a. commanded a \<longrightarrow> (\<exists> h. actOf a h)"
  shows "\<exists> h. actOf joy h"
  using assms by blast

lemma exclusion_from_each_kind_excludes_a_separate_virtue_under_the_received_classification:
  fixes virtue theological moral intellectual :: "'h \<Rightarrow> bool"
    and separateJoy :: "'h"
  assumes "\<forall> h. virtue h \<longrightarrow> theological h \<or> moral h \<or> intellectual h"
    "\<not> theological separateJoy \<and> \<not> moral separateJoy \<and> \<not> intellectual separateJoy"
  shows "\<not> virtue separateJoy"
  using assms by blast

lemma a_particular_vice_of_sorrow_can_have_a_general_root_while_joy_has_an_identifiable_special_habit:
  fixes derivesFrom :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and generalRoot particularHabit :: "'h \<Rightarrow> bool"
    and viciousSorrow joy :: "'a"
    and selfLove charity :: "'h"
  assumes "derivesFrom viciousSorrow selfLove \<and> generalRoot selfLove"
    "derivesFrom joy charity \<and> particularHabit charity"
    "\<forall> h. generalRoot h \<longrightarrow> \<not> particularHabit h"
  shows "selfLove \<noteq> charity \<and> derivesFrom viciousSorrow selfLove \<and> derivesFrom joy charity"
  using assms by blast

lemma hope_and_joy_differ_over_whether_the_object_adds_a_special_formal_description:
  fixes addsSpecialObject groundsNewHabit :: "'a \<Rightarrow> bool"
    and hope joy :: "'a"
  assumes "addsSpecialObject hope"
    "\<not> addsSpecialObject joy"
    "\<forall> a. groundsNewHabit a \<longrightarrow> addsSpecialObject a"
  shows "addsSpecialObject hope \<and> \<not> groundsNewHabit joy"
  using assms by blast

lemma a_commanded_subsequent_act_can_follow_love_in_the_previously_established_order:
  assumes "commanded Joy"
  shows "commanded Joy \<and> stage Love < stage Joy"
proof
  show "commanded Joy" using assms .
  have first: "stage Love < stage Desire" by (rule conjunct1[OF love_desire_enjoyment])
  have second: "stage Desire < stage Joy" by (rule conjunct2[OF love_desire_enjoyment])
  from first second show "stage Love < stage Joy" by (rule less_trans)
qed

end
