theory Celestial_Precedence_And_The_Entrance_Of_The_Head
  imports The_Subject_And_The_Power_Of_The_Ascension
begin

lemma being_in_heaven_would_exclude_being_above_the_heavens_if_the_psalm_meant_being_enclosed:
  fixes lord heaven :: "'p"
    and encloses above :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "encloses heaven lord"
    "\<forall> a b. encloses a b \<longrightarrow> \<not> above b a"
  shows "\<not> above lord heaven"
  using assms by blast

lemma the_location_of_the_throne_in_heaven_does_not_make_the_heavens_a_container_of_god:
  fixes lord heaven :: "'p"
    and contains :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "contains lord heaven"
    "\<forall> a b. contains a b \<longrightarrow> \<not> contains b a"
  shows "contains lord heaven \<and> \<not> contains heaven lord"
  using assms by blast

lemma a_barrier_to_all_bodily_passage_would_follow_from_the_objections_assumptions_about_the_intervening_heavens:
  fixes ascent :: "'e"
    and passes division sharesPlace :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. passes e \<longrightarrow> division e \<or> sharesPlace e"
    "\<not> division ascent"
    "\<not> sharesPlace ascent"
  shows "\<not> passes ascent"
  using assms by blast

lemma a_miraculous_passage_through_the_intervening_heavens_does_not_require_an_intrinsic_capacity_common_to_bodies:
  fixes passage :: "'e"
    and actual byDivinity :: "'e \<Rightarrow> bool"
  assumes "actual passage"
    "\<forall> e. actual e \<longrightarrow> byDivinity e"
  shows "byDivinity passage \<and> (\<exists> capacities. \<not> capacities passage \<and> byDivinity passage)"
proof -
  have all: "byDivinity passage \<and> (\<exists> capacities. \<not> capacities passage \<and> byDivinity passage) \<and> (\<exists> capacities. capacities passage \<and> byDivinity passage)" by (rule a_divinely_effected_event_need_not_be_an_intrinsic_capacity_of_all_glorified_bodies[where entry=passage and actual=actual and byDivinity=byDivinity, OF assms(1,2)])
  from all show ?thesis by blast
qed

lemma the_clouds_altitude_would_bound_christs_ascent_if_it_carried_him_for_the_entire_journey:
  fixes cloud christ :: "'e"
    and reachesAbove :: "'e \<Rightarrow> bool"
  assumes "\<not> reachesAbove cloud"
    "reachesAbove christ \<longrightarrow> reachesAbove cloud"
  shows "\<not> reachesAbove christ"
  using assms by blast

lemma the_cloud_in_acts_can_signify_divinity_without_being_the_vehicle_or_source_of_motion:
  fixes cloud :: "'e"
    and signifies transports :: "'e \<Rightarrow> bool"
  assumes "signifies cloud"
    "\<not> transports cloud"
  shows "\<not> (\<forall> e. signifies e \<longrightarrow> transports e)"
  using assms by blast

lemma perpetual_rest_above_the_heavens_would_be_excluded_if_such_rest_remained_against_nature:
  fixes heavenlyRest :: "'s"
    and forced perpetual :: "'s \<Rightarrow> bool"
  assumes "forced heavenlyRest"
    "\<forall> s. forced s \<longrightarrow> \<not> perpetual s"
  shows "\<not> perpetual heavenlyRest"
  using assms by blast

lemma a_glorified_bodys_obedience_to_the_soul_removes_the_supposed_violence_of_its_heavenly_rest:
  fixes body :: "'b"
    and conformed restingWillingly forcedRest :: "'b \<Rightarrow> bool"
  assumes "conformed body"
    "\<forall> b. conformed b \<longrightarrow> restingWillingly b"
    "\<forall> b. restingWillingly b \<longrightarrow> \<not> forcedRest b"
  shows "restingWillingly body \<and> \<not> forcedRest body"
  using assms by blast

lemma the_universal_in_ephesians_four_includes_each_of_the_heavens_in_its_assertion:
  fixes h :: "'h"
    and heavenly exceeded :: "'h \<Rightarrow> bool"
  assumes "\<forall> x. heavenly x \<longrightarrow> exceeded x"
    "heavenly h"
  shows "exceeded h"
  using assms by blast

lemma the_comparison_of_body_and_spirit_would_fail_if_every_comparison_required_univocal_location:
  fixes body spirit :: "'r"
    and localMode :: "'r \<Rightarrow> 'r"
    and comparable :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "localMode body \<noteq> localMode spirit"
    "\<forall> a b. comparable a b \<longrightarrow> localMode a = localMode b"
  shows "\<not> comparable body spirit"
  using assms by blast

lemma different_modes_of_presence_can_still_admit_a_comparison_by_dignity:
  fixes body spirit :: "'r"
    and mode :: "'r \<Rightarrow> 'r"
    and greater higher :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "mode body \<noteq> mode spirit"
    "greater body spirit"
    "\<forall> a b. greater a b \<longrightarrow> higher a b"
  shows "higher body spirit \<and> mode body \<noteq> mode spirit"
  using assms by blast

lemma augustines_natural_precedence_of_spirit_would_determine_the_result_if_natural_rank_were_the_only_measure:
  fixes body angel :: "'e"
    and naturallyHigher above :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "naturallyHigher angel body"
    "\<forall> a b. naturallyHigher a b \<longrightarrow> \<not> above b a"
  shows "\<not> above body angel"
  using assms by blast

lemma the_dignity_of_personal_union_furnishes_a_ground_of_comparison_additional_to_natural_bodily_rank:
  fixes christ angel :: "'e"
    and union creature :: "'e \<Rightarrow> bool"
    and superior naturalPrecedence :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "union christ"
    "creature angel"
    "\<forall> x y. union x \<longrightarrow> creature y \<longrightarrow> superior x y"
    "naturalPrecedence angel christ"
  shows "superior christ angel \<and> naturalPrecedence angel christ"
proof -
  have higher: "superior christ angel" by (rule superiority_over_spiritual_creatures_belongs_to_the_personal_union[where christ=christ and angel=angel and graceOfUnion=union and exceedsCreatureInDignity=superior and creature=creature, OF assms(1-3)])
  from higher assms(4) show ?thesis by blast
qed

lemma the_absence_of_an_empty_higher_place_rules_out_ascent_only_on_the_proposed_physical_interpretation:
  fixes occupies :: "'b \<Rightarrow> 'l \<Rightarrow> bool"
    and higher :: "'l \<Rightarrow> bool"
  assumes "\<forall> l. \<exists> b. occupies b l"
    "\<forall> b l. occupies b l \<longrightarrow> \<not> higher l"
  shows "\<forall> l. \<not> higher l"
  using assms by blast

lemma the_worth_of_a_place_and_the_dignity_of_its_occupant_have_distinct_objects:
  fixes place occupant spirit :: "'e"
    and aboveInWorth :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> aboveInWorth place spirit"
    "aboveInWorth occupant spirit"
  shows "occupant \<noteq> place"
  using assms by metis

lemma ephesians_one_extends_christs_precedence_to_the_principalities_and_powers_it_names:
  fixes angel :: "'e"
    and principality placedAbove :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. principality x \<longrightarrow> placedAbove x"
    "principality angel"
  shows "placedAbove angel"
  using assms by blast

lemma being_the_reward_of_exaltation_would_exclude_saving_causality_if_merit_exhausted_causality:
  fixes ascension :: "'e"
    and reward merits saves :: "'e \<Rightarrow> bool"
  assumes "reward ascension"
    "\<forall> e. reward e \<longrightarrow> \<not> merits e"
    "\<forall> e. saves e \<longrightarrow> merits e"
  shows "\<not> saves ascension"
  using assms by blast

lemma a_nonmeritorious_effective_cause_can_contribute_to_salvation_on_the_same_distinction_used_for_resurrection:
  fixes ascension divinity salvation :: "'e"
    and instrumentOf produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and merits :: "'e \<Rightarrow> bool"
  assumes "instrumentOf ascension divinity"
    "produces divinity salvation"
    "\<forall> x y z. instrumentOf x y \<longrightarrow> produces y z \<longrightarrow> produces x z"
    "\<not> merits ascension"
  shows "(produces ascension salvation \<and> produces divinity salvation) \<and> \<not> merits ascension"
proof -
  have effect: "produces ascension salvation \<and> produces divinity salvation" by (rule instrumental_human_action_does_not_displace_the_principal_divine_cause[where humanAct=ascension and divinePower=divinity and miracle=salvation and instrumentOf=instrumentOf and produces=produces, OF assms(1-3)])
  from effect assms(4) show ?thesis by blast
qed

lemma the_attribution_of_access_to_the_blood_in_hebrews_excludes_the_ascension_only_if_the_cause_of_access_is_unique:
  fixes passion ascension :: "'e"
    and opens :: "'e \<Rightarrow> bool"
  assumes "opens passion"
    "passion \<noteq> ascension"
    "\<forall> a b. opens a \<longrightarrow> opens b \<longrightarrow> a = b"
  shows "\<not> opens ascension"
  using assms by metis

lemma the_removal_of_the_barrier_in_the_passion_and_the_heads_actual_entrance_both_contribute_to_the_members_access:
  fixes passion ascension :: "'e"
    and removes leads contributes :: "'e \<Rightarrow> bool"
  assumes "removes passion"
    "leads ascension"
    "\<forall> e. removes e \<longrightarrow> contributes e"
    "\<forall> e. leads e \<longrightarrow> contributes e"
    "passion \<noteq> ascension"
  shows "(contributes passion \<and> contributes ascension) \<and> \<not> (\<forall> a b. contributes a \<longrightarrow> contributes b \<longrightarrow> a = b)"
  by (rule removing_the_obstacle_and_leading_into_possession_can_be_assigned_to_distinct_events[where passion=passion and ascension=ascension and removesBarrier=removes and leadsIn=leads and contributes=contributes, OF assms(1-5)])

lemma the_return_in_acts_would_conflict_with_permanent_heavenly_reign_if_permanence_excluded_every_other_appearance:
  fixes appearance :: "'t"
    and onEarth dignity :: "'t \<Rightarrow> bool"
  assumes "onEarth appearance"
    "\<forall> t. dignity t \<longrightarrow> \<not> onEarth t"
  shows "\<not> (\<forall> t. dignity t)"
  using assms by blast

lemma an_appearance_to_paul_is_compatible_with_a_permanent_right_to_the_heavenly_dwelling:
  fixes damascus :: "'t"
    and heavenlyRight earthlyAppearance :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. heavenlyRight t"
    "earthlyAppearance damascus"
  shows "(\<exists> t. heavenlyRight t \<and> earthlyAppearance t) \<and> \<not> (\<forall> t. heavenlyRight t \<longrightarrow> \<not> earthlyAppearance t)"
  using assms by blast

lemma the_benefit_of_christs_departure_is_asserted_for_the_disciples_in_john_sixteen:
  fixes departure ascension :: "'e"
    and benefits :: "'e \<Rightarrow> bool"
  assumes "benefits departure"
    "departure = ascension"
  shows "benefits ascension"
  using assms by metis

end
