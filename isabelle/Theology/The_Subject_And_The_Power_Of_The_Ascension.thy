theory The_Subject_And_The_Power_Of_The_Ascension
  imports Lombard_Death_And_Personal_Union_Arguments Aquinas_TertiaAscension The_Two_Orders_Of_Resurrection_And_Their_Cause
begin

lemma an_unqualified_rule_identifying_optimal_possession_of_good_with_immobility_would_exclude_ascent:
  fixes christ :: "'s"
    and perfect moves :: "'s \<Rightarrow> bool"
  assumes "perfect christ"
    "\<forall> s. perfect s \<longrightarrow> \<not> moves s"
  shows "\<not> moves christ"
  using assms by blast

lemma the_created_nature_retains_susceptibility_to_change_after_its_assumption:
  fixes humanity deity :: "'n"
    and created mutable :: "'n \<Rightarrow> bool"
  assumes "created humanity"
    "\<forall> n. created n \<longrightarrow> mutable n"
    "\<not> mutable deity"
  shows "mutable humanity \<and> humanity \<noteq> deity"
  using assms by metis

lemma absence_of_gain_in_essential_glory_would_exclude_motion_if_every_fitting_motion_increased_essential_glory:
  fixes ascent :: "'e"
    and fitting increasesGlory :: "'e \<Rightarrow> bool"
  assumes "\<not> increasesGlory ascent"
    "\<forall> e. fitting e \<longrightarrow> increasesGlory e"
  shows "\<not> fitting ascent"
  using assms by blast

lemma a_change_in_the_fittingness_of_location_can_accompany_unchanged_essential_glory:
  fixes before after :: "'t"
    and essential :: "'t \<Rightarrow> nat"
    and fittingPlace :: "'t \<Rightarrow> bool"
  assumes "essential before = essential after"
    "fittingPlace after"
    "\<not> fittingPlace before"
  shows "essential before = essential after \<and> before \<noteq> after"
  using assms by metis

lemma the_desire_to_see_christ_again_supports_continued_presence_only_under_a_rule_of_exclusive_benefit:
  fixes company :: "'m"
    and desired mostBeneficial :: "'m \<Rightarrow> bool"
  assumes "desired company"
    "\<forall> m. desired m \<longrightarrow> mostBeneficial m"
  shows "mostBeneficial company"
  using assms by blast

lemma divine_presence_and_the_heads_entry_leave_the_members_a_ground_for_hope_after_the_withdrawal_of_bodily_presence:
  fixes head disciple :: "'p"
    and enters bodilyPresent divinePresent :: "'p \<Rightarrow> bool"
    and united hopes :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "enters head"
    "united disciple head"
    "\<forall> x y. united x y \<longrightarrow> enters y \<longrightarrow> hopes x y"
    "\<not> bodilyPresent head"
    "divinePresent head"
  shows "(hopes disciple head \<and> divinePresent head) \<and> \<not> bodilyPresent head"
proof -
  have hope: "hopes disciple head" by (rule the_heads_entry_gives_the_members_a_reason_for_hope[where head=head and member=disciple and entersGlory=enters and unitedTo=united and hopesToFollow=hopes, OF assms(1-3)])
  from hope assms(4,5) show ?thesis by blast
qed

lemma the_lack_of_a_new_bodily_change_would_exclude_a_later_ascent_only_if_the_time_of_departure_depended_on_bodily_state_alone:
  fixes easter fortieth :: "'t"
    and state :: "'t \<Rightarrow> 's"
    and fitting :: "'t \<Rightarrow> bool"
  assumes "state easter = state fortieth"
    "\<forall> t u. state t = state u \<longrightarrow> (fitting t \<longleftrightarrow> fitting u)"
    "\<not> fitting easter"
  shows "\<not> fitting fortieth"
  using assms by metis

lemma the_interval_for_evidence_can_explain_a_delay_while_the_glorified_condition_remains_the_same:
  fixes early later :: "'t"
    and state :: "'t \<Rightarrow> 's"
    and completeWitness :: "'t \<Rightarrow> bool"
  assumes "state early = state later"
    "completeWitness later"
    "\<not> completeWitness early"
  shows "state early = state later \<and> \<not> (\<forall> t u. state t = state u \<longrightarrow> (completeWitness t \<longleftrightarrow> completeWitness u))"
  using assms by metis

lemma the_announcement_to_mary_names_the_father_as_the_goal_of_ascent:
  fixes son father :: "'p"
    and announcesAscentTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "announcesAscentTo son father"
  shows "\<exists> p. announcesAscentTo son p"
  using assms by blast

lemma earlier_predications_of_ascent_would_entail_literal_divine_motion_if_every_predication_were_literal:
  fixes god :: "'p"
    and describedAsAscending movedLocally :: "'p \<Rightarrow> bool"
  assumes "describedAsAscending god"
    "\<forall> p. describedAsAscending p \<longrightarrow> movedLocally p"
  shows "movedLocally god"
  using assms by blast

lemma a_prophetic_or_figurative_predication_of_ascent_does_not_imply_spatial_displacement_of_the_divine_nature:
  fixes humanHeart :: "'e"
    and figuresAscent localMovement :: "'e \<Rightarrow> bool"
  assumes "figuresAscent humanHeart"
    "\<not> localMovement humanHeart"
  shows "\<not> (\<forall> e. figuresAscent e \<longrightarrow> localMovement e)"
  using assms by blast

lemma the_same_subject_of_ascent_and_descent_would_require_the_same_respect_only_under_an_extra_identity_principle:
  fixes descent ascent divine :: "'r"
  assumes "descent = divine"
    "ascent = descent"
  shows "ascent = divine"
  using assms by metis

lemma the_same_divine_and_human_subject_of_ascent_and_descent_does_not_make_bodily_motion_proper_to_divinity:
  fixes sonOfMan sonOfGod :: "'p"
    and human divine :: "'r"
    and locallyAscends :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "sonOfMan = sonOfGod"
    "locallyAscends sonOfMan human"
    "\<not> locallyAscends sonOfGod divine"
  shows "locallyAscends sonOfGod human \<and> \<not> locallyAscends sonOfMan divine"
  by (rule one_personal_referent_allows_either_title_without_assigning_crucifixion_to_divinity[where sonOfMan=sonOfMan and sonOfGod=sonOfGod and human=human and divine=divine and crucified=locallyAscends, OF assms(1-3)])

lemma ascending_to_the_father_would_exclude_reference_to_the_humanity_if_it_meant_reaching_equality_of_nature:
  fixes human :: "'r"
    and reaches equalsByNature :: "'r \<Rightarrow> bool"
  assumes "\<not> equalsByNature human"
    "\<forall> r. reaches r \<longrightarrow> equalsByNature r"
  shows "\<not> reaches human"
  using assms by blast

lemma sitting_at_the_fathers_right_can_be_referred_to_each_nature_with_distinct_meanings:
  fixes human divine :: "'r"
    and naturalEquality exalted saidToSit :: "'r \<Rightarrow> bool"
  assumes "naturalEquality divine"
    "exalted human"
    "\<forall> r. naturalEquality r \<longrightarrow> saidToSit r"
    "\<forall> r. exalted r \<longrightarrow> saidToSit r"
  shows "saidToSit divine \<and> saidToSit human"
  using assms by blast

lemma the_gloss_on_ephesians_predicates_ascent_and_descent_of_the_humanity:
  fixes human :: "'r"
    and ascends descends :: "'r \<Rightarrow> bool"
  assumes "ascends human \<and> descends human"
  shows "\<exists> r. ascends r \<and> descends r"
  using assms by blast

lemma the_passive_language_of_being_taken_up_excludes_self_agency_only_on_an_exclusive_reading_of_agency:
  fixes christ :: "'p"
    and takenUp ownPower :: "'p \<Rightarrow> bool"
  assumes "takenUp christ"
    "\<forall> p. takenUp p \<longrightarrow> \<not> ownPower p"
  shows "\<not> ownPower christ"
  using assms by blast

lemma the_ascent_can_be_attributed_to_the_father_and_to_the_son_by_the_same_divine_power:
  fixes father son :: "'p"
    and power :: "'p \<Rightarrow> 'a"
    and lifts :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "lifts (power father) son"
    "power father = power son"
    "father \<noteq> son"
  shows "(lifts (power father) son \<and> lifts (power son) son) \<and> father \<noteq> son"
  by (rule the_fathers_and_the_sons_shared_divine_power_allows_both_attributions_of_the_rising[where father=father and son=son and power=power and raises=lifts, OF assms(1-3)])

lemma treating_the_tendency_of_an_earthly_body_as_an_exhaustive_account_of_its_power_would_exclude_unaided_ascent:
  fixes body :: "'b"
    and earthy ownAscent :: "'b \<Rightarrow> bool"
  assumes "earthy body"
    "\<forall> b. earthy b \<longrightarrow> \<not> ownAscent b"
  shows "\<not> ownAscent body"
  using assms by blast

lemma the_glorified_souls_ability_to_move_the_body_is_distinct_from_elemental_bodily_tendency:
  fixes body :: "'b"
    and obeys wills ascent elementalAscent :: "'b \<Rightarrow> bool"
  assumes "obeys body"
    "wills body"
    "\<forall> b. obeys b \<longrightarrow> wills b \<longrightarrow> ascent b"
    "\<not> elementalAscent body"
  shows "ascent body \<and> \<not> elementalAscent body"
proof -
  have motion: "ascent body" by (rule the_power_of_the_glorified_soul_provides_an_intrinsic_cause_of_bodily_ascent[where body=body and obedientToSoul=obeys and soulWillsAscent=wills and canAscendByOwnPower=ascent, OF assms(1-3)])
  from motion assms(4) show ?thesis by blast
qed

lemma the_visible_duration_of_ascent_would_rule_out_divine_power_if_every_divine_effect_were_instantaneous:
  fixes ascent :: "'e"
    and instantaneous fromGod :: "'e \<Rightarrow> bool"
  assumes "\<not> instantaneous ascent"
    "\<forall> e. fromGod e \<longrightarrow> instantaneous e"
  shows "\<not> fromGod ascent"
  using assms by blast

lemma divisible_spatial_motion_can_have_duration_under_divine_power:
  fixes ascent :: "'e"
    and spatialParts temporalParts fromGod :: "'e \<Rightarrow> bool"
  assumes "spatialParts ascent"
    "\<forall> e. spatialParts e \<longrightarrow> temporalParts e"
    "fromGod ascent"
  shows "temporalParts ascent \<and> \<not> (\<forall> e. fromGod e \<longrightarrow> \<not> temporalParts e)"
  using assms by blast

lemma gregory_distinguishes_elijahs_chariot_from_the_power_attributed_to_christs_ascent:
  fixes elijah christ :: "'p"
    and helped creator hasPower :: "'p \<Rightarrow> bool"
  assumes "helped elijah"
    "creator christ"
    "\<forall> p. creator p \<longrightarrow> hasPower p"
  shows "helped elijah \<and> hasPower christ"
  using assms by blast

end
