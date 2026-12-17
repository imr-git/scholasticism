theory The_Perfection_Of_Charity_The_Counsels_And_The_Two_Sons_Disputed
  imports Charity_And_The_State_Of_Perfection Lombard_Ordered_Affection_And_Enemies_Arguments The_Three_Interior_Powers_And_The_Command_Of_Exterior_Acts_Disputed Uprightness_The_Divided_Work_And_The_Three_Stages_Of_Freedom_Disputed
begin

lemma pauls_call_to_be_mature_in_understanding_concerns_a_different_power_from_the_affection_in_which_charity_resides:
  fixes knows loves :: "'p \<Rightarrow> bool"
    and judges :: "'p"
  assumes "knows judges"
    "\<not> loves judges"
  shows "\<not> (\<forall> p. knows p \<longrightarrow> loves p)"
  using assms by blast

lemma accord_in_truth_can_depend_on_charitys_role_in_bringing_minds_to_consent:
  fixes charity consent trueJudgment accord :: "'p \<Rightarrow> bool"
    and assemblyMember :: "'p"
  assumes "charity assemblyMember"
    "\<forall> p. charity p \<longrightarrow> consent p"
    "trueJudgment assemblyMember"
    "\<forall> p. consent p \<longrightarrow> trueJudgment p \<longrightarrow> accord p"
  shows "accord assemblyMember"
  using assms by blast

lemma pauls_armor_image_supplies_multiple_virtues_where_the_objector_negates_a_single_exclusive_constituent:
  fixes belongs :: "'v \<Rightarrow> bool"
    and justice faith :: "'v"
  assumes "belongs justice"
    "belongs faith"
    "justice \<noteq> faith"
  shows "(\<exists> v w. belongs v \<and> belongs w \<and> v \<noteq> w) \<and> \<not> (\<forall> v w. belongs v \<longrightarrow> belongs w \<longrightarrow> v = w)"
  using assms by blast

lemma attainment_of_the_end_through_union_with_god_supplies_a_different_ground_of_perfection_from_a_particular_virtue:
  fixes charity united reaches :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "charity person"
    "\<forall> p. charity p \<longrightarrow> united p"
    "\<forall> p. united p \<longrightarrow> reaches p"
  shows "reaches person"
  by (rule attaining_the_last_end_through_charity_explains_its_place_in_perfection[where hasCharity=charity and unitedToGod=united and attainsEnd=reaches and person=person, OF assms])

lemma the_perfect_work_named_by_james_identifies_an_act_of_patience_without_making_every_perfect_work_one_of_endurance:
  fixes patient excellent :: "'a \<Rightarrow> bool"
    and endurance otherAct :: "'a"
  assumes "patient endurance \<and> excellent endurance"
    "excellent otherAct \<and> \<not> patient otherAct"
  shows "excellent endurance \<and> \<not> (\<forall> a. excellent a \<longrightarrow> patient a)"
  using assms by blast

lemma patient_endurance_can_express_the_love_preserved_through_an_affliction:
  fixes loves tried endures retains :: "'p \<Rightarrow> bool"
    and believer :: "'p"
  assumes "loves believer"
    "tried believer"
    "\<forall> p. loves p \<longrightarrow> tried p \<longrightarrow> endures p"
    "\<forall> p. loves p \<longrightarrow> endures p \<longrightarrow> retains p"
  shows "endures believer \<and> retains believer"
  using assms by blast

lemma the_bond_of_perfection_in_colossians_can_unite_different_virtues_in_their_orientation_to_one_end:
  fixes directed :: "'v \<Rightarrow> 'e \<Rightarrow> bool"
    and boundByLove :: "'v \<Rightarrow> bool"
    and faith justice :: "'v"
    and endOfLove :: "'e"
  assumes "faith \<noteq> justice \<and> boundByLove faith \<and> boundByLove justice"
    "\<forall> v. boundByLove v \<longrightarrow> directed v endOfLove"
  shows "\<exists> v w. v \<noteq> w \<and> directed v endOfLove \<and> directed w endOfLove"
  using assms by blast

lemma pauls_cessation_of_the_partial_excludes_the_complete_future_mode_as_long_as_faith_and_hope_remain_in_their_present_mode:
  fixes partialMode heavenly :: "'t \<Rightarrow> bool"
    and way :: "'t"
  assumes "partialMode way"
    "\<forall> t. heavenly t \<longrightarrow> \<not> partialMode t"
  shows "\<not> heavenly way"
  using assms by blast

lemma applying_pauls_promise_to_heaven_leaves_room_for_the_same_charity_to_exist_before_its_present_imperfection_ceases:
  fixes way glory :: "'t"
    and love incomplete :: "'t \<Rightarrow> bool"
  assumes "love way \<and> incomplete way"
    "love glory \<and> \<not> incomplete glory"
  shows "(love way \<and> love glory) \<and> \<not> (\<forall> t. love t \<longrightarrow> incomplete t)"
  by (rule the_enduring_charity_of_contemplation_does_not_require_the_wayfarers_present_mode_to_persist[where way=way and glory=glory and love=love and imperfect=incomplete, OF assms])

lemma if_having_no_fault_whatever_is_required_then_the_faults_mentioned_by_james_exclude_that_perfection_here:
  fixes earthly offends faultless :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. earthly p \<longrightarrow> offends p"
    "\<forall> p. faultless p \<longrightarrow> \<not> offends p"
  shows "\<forall> p. earthly p \<longrightarrow> \<not> faultless p"
  using assms by blast

lemma the_mature_wayfarers_remaining_weakness_does_not_erase_the_distinction_between_earthly_and_heavenly_perfection:
  fixes mature room :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "mature person"
    "room person"
  shows "\<not> (\<forall> p. mature p \<longrightarrow> \<not> room p)"
  by (rule relative_perfection_on_the_way_can_coexist_with_room_to_grow[where perfectForWay=mature and hasFurtherDegree=room and mature=person, OF assms])

lemma habitual_readiness_toward_all_neighbors_does_not_mean_actually_attending_to_every_individual_at_once:
  fixes ready attends :: "'p \<Rightarrow> bool"
    and absentNeighbor :: "'p"
  assumes "\<forall> p. ready p"
    "\<not> attends absentNeighbor"
  shows "(\<exists> p. ready p \<and> \<not> attends p) \<and> \<not> (\<forall> p. attends p)"
  using assms by blast

lemma augustines_extension_of_love_to_an_enemy_is_distinct_from_the_intensity_shown_by_what_a_person_will_bear:
  fixes friend enemy :: "'p" and narrow broad :: "'p \<Rightarrow> bool" and intensity :: "'p \<Rightarrow> nat"
  assumes older: "narrow friend" and extension: "\<forall>p. narrow p \<longrightarrow> broad p"
    and added: "broad enemy \<and> \<not>narrow enemy" and degree: "intensity enemy < intensity friend"
  shows "(\<exists>p. broad p \<and> \<not>narrow p) \<and> \<not>(intensity friend \<le> intensity enemy)"
proof -
  have h: "(broad friend \<and> broad enemy) \<and> (\<exists>p. broad p \<and> \<not>narrow p) \<and> intensity enemy < intensity friend"
    by (rule a_wider_love_can_encompass_an_enemy_without_claiming_that_the_enemy_is_loved_more_intensely[where friend=friend and enemy=enemy and narrow=narrow and broad=broad and intensity=intensity, OF older extension added degree])
  from h show ?thesis by auto
qed

lemma matthews_call_to_perfection_presupposes_an_attainable_sense_on_the_principle_that_divine_law_does_not_command_the_impossible:
  fixes commanded attainable :: "'g \<Rightarrow> bool"
    and goal :: "'g"
  assumes "commanded goal"
    "\<forall> g. commanded g \<longrightarrow> attainable g"
  shows "attainable goal"
  using assms by blast

lemma matthews_instruction_to_sell_and_follow_establishes_a_route_to_perfection_only_with_an_account_of_the_end:
  fixes enables :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and renunciation following :: "'a"
  assumes "enables renunciation following"
    "renunciation \<noteq> following"
  shows "\<exists> a e. enables a e \<and> a \<noteq> e"
  using assms by blast

lemma the_sale_of_possessions_can_remove_a_hindrance_to_the_following_that_jesus_commands:
  fixes removes :: "'c \<Rightarrow> 'o \<Rightarrow> bool"
    and distracts :: "'o \<Rightarrow> bool"
    and assists :: "'c \<Rightarrow> bool"
    and sale :: "'c"
    and care :: "'o"
  assumes "removes sale care"
    "distracts care"
    "\<forall> c obstacle. removes c obstacle \<longrightarrow> distracts obstacle \<longrightarrow> assists c"
  shows "assists sale"
  by (rule a_counsel_can_remove_an_obstacle_to_the_fulfillment_of_a_precept[where removes=removes and impedesCharity=distracts and assistsLove=assists and counsel=sale and worldlyCare=care, OF assms])

lemma the_inference_from_a_universal_precept_to_universal_highest_attainment_needs_an_extra_premise_about_its_fulfillment:
  fixes fulfills highest :: "'p \<Rightarrow> bool"
    and beginner :: "'p"
  assumes "fulfills beginner"
    "\<not> highest beginner"
  shows "\<not> (\<forall> p. fulfills p \<longrightarrow> highest p)"
  using assms by blast

lemma a_precept_can_point_toward_the_final_degree_while_one_who_reaches_its_lowest_permitted_degree_escapes_transgression:
  fixes minimum highest transgress :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "minimum pilgrim \<and> \<not> highest pilgrim"
    "\<forall> p. minimum p \<longrightarrow> \<not> transgress p"
  shows "\<not> transgress pilgrim \<and> \<not> (\<forall> p. \<not> highest p \<longrightarrow> transgress p)"
  using assms by blast

lemma a_person_can_already_be_observing_the_commandment_while_charity_is_at_its_beginning_and_still_grows:
  fixes beginner grows :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "beginner person"
    "grows person"
  shows "\<not> (\<forall> p. beginner p \<longrightarrow> \<not> grows p)"
  by (rule progress_by_a_beginner_refutes_the_claim_that_beginners_never_make_progress[where beginner=beginner and makesProgress=grows and person=person, OF assms])

lemma having_the_form_of_charity_at_its_beginning_can_precede_the_freedom_gained_through_further_growth:
  fixes charity primary laterFreedom :: "'t \<Rightarrow> bool"
    and beginning maturity :: "'t"
  assumes "charity beginning \<and> \<not> laterFreedom beginning"
    "charity maturity \<and> laterFreedom maturity"
    "\<forall> t. charity t \<longrightarrow> primary t"
  shows "primary beginning \<and> laterFreedom maturity \<and> \<not> (\<forall> t. primary t \<longrightarrow> laterFreedom t)"
  using assms by blast

lemma the_wholehearted_command_places_the_end_within_the_precept_and_claims_the_acts_by_which_the_intention_is_carried_out:
  fixes intellect will memory :: "'f"
    and power :: "'i \<Rightarrow> 'f"
    and inward :: "'i \<Rightarrow> bool"
    and executes :: "'e \<Rightarrow> 'i"
    and outward :: "'e \<Rightarrow> bool"
  assumes "\<forall> i. power i = intellect \<or> power i = will \<or> power i = memory"
    "\<forall> i. power i = intellect \<longrightarrow> inward i"
    "\<forall> i. power i = will \<longrightarrow> inward i"
    "\<forall> i. power i = memory \<longrightarrow> inward i"
    "\<forall> e. inward (executes e) \<longrightarrow> outward e"
  shows "(\<forall> i. inward i) \<and> (\<forall> e. outward e)"
  by (rule the_gloss_on_the_three_interior_powers_and_the_obedience_of_exterior_acts_have_distinct_scopes[where intellect=intellect and will=will and memory=memory and power=power and inward=inward and executes=executes and outward=outward, OF assms])

lemma the_analogy_between_bodily_maturity_and_spiritual_maturity_supports_an_interior_state_before_any_public_obligation_is_considered:
  fixes inwardMaturity outwardProfession :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "inwardMaturity person"
    "\<not> outwardProfession person"
  shows "\<not> (\<forall> p. inwardMaturity p \<longrightarrow> outwardProfession p)"
  using assms by blast

lemma the_temporal_growth_by_which_a_person_matures_inwardly_need_not_change_what_is_publicly_undertaken:
  fixes inner :: "'t \<Rightarrow> 'i"
    and exterior :: "'t \<Rightarrow> 'e"
    and earlier later :: "'t"
  assumes "inner earlier \<noteq> inner later"
    "exterior earlier = exterior later"
  shows "\<not> (\<forall> a d. inner a \<noteq> inner d \<longrightarrow> exterior a \<noteq> exterior d)"
  using assms by blast

lemma a_transition_out_of_a_contrary_and_a_later_increase_in_the_same_quality_can_be_changes_of_distinct_kinds:
  fixes grace :: "'t \<Rightarrow> bool"
    and unconverted converted grown :: "'t"
  assumes "\<not> grace unconverted"
    "grace converted"
    "grace grown"
  shows "(grace converted \<and> grace grown) \<and> unconverted \<noteq> converted"
  using assms by metis

lemma growth_within_grace_can_leave_intact_the_liberty_already_received_at_conversion:
  fixes grace free :: "'t \<Rightarrow> bool"
    and beginning maturity :: "'t"
  assumes "grace beginning"
    "grace maturity"
    "\<forall> t. grace t \<longrightarrow> free t"
  shows "free beginning \<and> free maturity"
  using assms by blast

lemma charitys_release_from_sin_concerns_what_previously_bound_the_person:
  fixes charity bondage released :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "charity person"
    "\<forall> p. charity p \<longrightarrow> \<not> bondage p"
    "\<forall> p. \<not> bondage p \<longrightarrow> released p"
  shows "released person"
  using assms by blast

lemma once_the_condition_of_servitude_has_ceased_further_increase_of_charity_need_not_mark_a_second_release:
  fixes bound advanced :: "'t \<Rightarrow> bool"
    and before after :: "'t"
  assumes "\<not> bound before"
    "advanced after \<and> \<not> bound after"
  shows "advanced after \<and> \<not> (bound before \<and> \<not> bound after)"
  using assms by blast

lemma a_failed_profession_supplies_only_one_direction_until_the_second_son_provides_the_converse_witness:
  "(\<exists>profess fulfills :: bool \<Rightarrow> bool.
       (\<exists>p. profess p \<and> \<not>fulfills p) \<and> \<not>(\<exists>q. \<not>profess q \<and> fulfills q)) \<and>
    (\<exists>profess fulfills :: bool \<Rightarrow> bool.
       (\<exists>p. profess p \<and> \<not>fulfills p) \<and> (\<exists>q. \<not>profess q \<and> fulfills q))"
proof
  show "\<exists>profess fulfills :: bool \<Rightarrow> bool.
        (\<exists>p. profess p \<and> \<not>fulfills p) \<and> \<not>(\<exists>q. \<not>profess q \<and> fulfills q)"
    by (intro exI[where x="\<lambda>_. True"] exI[where x="\<lambda>_. False"]) simp
  show "\<exists>profess fulfills :: bool \<Rightarrow> bool.
        (\<exists>p. profess p \<and> \<not>fulfills p) \<and> (\<exists>q. \<not>profess q \<and> fulfills q)"
    by (rule exterior_profession_and_interior_fulfillment_are_logically_independent)
qed

end
