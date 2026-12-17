theory The_Burial_As_Witness_Sign_And_Interval
  imports Personal_Identity_Living_Form_And_Instrumental_Power
begin

lemma a_free_person_could_not_be_enclosed_if_enclosure_always_negated_freedom:
  fixes christ :: "'p"
    and free enclosed :: "'p \<Rightarrow> bool"
  assumes "free christ"
    "\<forall> p. enclosed p \<longrightarrow> \<not> free p"
  shows "\<not> enclosed christ"
  using assms by blast

lemma having_been_enclosed_is_compatible_with_the_freedom_to_emerge_again:
  fixes christ :: "'p"
    and enclosed emerges canLeave :: "'p \<Rightarrow> bool"
  assumes "enclosed christ"
    "emerges christ"
    "\<forall> p. emerges p \<longrightarrow> canLeave p"
  shows "(enclosed christ \<and> canLeave christ) \<and> \<not> (\<forall> p. enclosed p \<longrightarrow> \<not> canLeave p)"
  using assms by blast

lemma the_objectors_fittingness_test_requires_a_salvific_significance_for_the_burial:
  fixes burial :: "'e"
    and fitting beneficial :: "'e \<Rightarrow> bool"
  assumes "\<not> beneficial burial"
    "\<forall> e. fitting e \<longrightarrow> beneficial e"
  shows "\<not> fitting burial"
  using assms by blast

lemma a_death_and_its_burial_can_both_figure_in_the_glosss_account_of_the_reception_of_the_nations:
  fixes nations :: "'p"
    and death burial :: "'e"
    and contributesTo :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "contributesTo death nations \<and> contributesTo burial nations"
    "death \<noteq> burial"
  shows "\<exists> a b. a \<noteq> b \<and> contributesTo a nations \<and> contributesTo b nations"
  using assms by blast

lemma the_objection_to_predicating_burial_of_god_requires_an_inference_from_personal_attribution_to_unfitness:
  fixes burial :: "'e"
    and attributedToGod permitted :: "'e \<Rightarrow> bool"
  assumes "attributedToGod burial"
    "\<forall> e. attributedToGod e \<longrightarrow> \<not> permitted e"
  shows "\<not> permitted burial"
  using assms by blast

lemma a_saving_event_predicated_of_the_person_can_express_mercy_without_an_injury_to_the_divine_nature:
  fixes burial :: "'e"
    and saves showsMercy injuresDeity attributed :: "'e \<Rightarrow> bool"
  assumes "saves burial"
    "\<forall> e. saves e \<longrightarrow> showsMercy e"
    "\<not> injuresDeity burial"
    "attributed burial"
  shows "(showsMercy burial \<and> attributed burial) \<and> \<not> (\<forall> e. attributed e \<longrightarrow> injuresDeity e)"
  using assms by blast

lemma matthew_records_an_approved_act_explicitly_referred_to_preparation_for_burial:
  fixes anointing burial :: "'e"
    and good :: "'e \<Rightarrow> bool"
    and prepares :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "good anointing"
    "prepares anointing burial"
  shows "\<exists> e. good e \<and> prepares e burial"
  using assms by blast

lemma mark_distinguishes_the_official_confirmation_of_death_from_the_later_burial:
  fixes caseOfChrist :: "'e"
    and granted report established :: "'e \<Rightarrow> bool"
  assumes "granted caseOfChrist"
    "\<forall> e. granted e \<longrightarrow> report e"
    "\<forall> e. report e \<longrightarrow> established e"
  shows "report caseOfChrist \<and> established caseOfChrist"
  using assms by blast

lemma requiring_equal_public_honor_at_death_and_burial_would_make_the_accounts_conflict:
  fixes death burial :: "'e"
    and honored :: "'e \<Rightarrow> bool"
  assumes "\<not> honored death"
    "honored burial \<longrightarrow> honored death"
  shows "\<not> honored burial"
  using assms by blast

lemma patience_in_one_agent_and_devotion_in_others_can_be_shown_in_successive_events:
  fixes death burial :: "'e"
    and honored witnessesPatience displaysDevotion :: "'e \<Rightarrow> bool"
  assumes "\<not> honored death \<and> witnessesPatience death"
    "honored burial \<and> displaysDevotion burial"
  shows "(witnessesPatience death \<and> displaysDevotion burial) \<and> death \<noteq> burial"
  using assms by metis

lemma an_earlier_anointing_would_make_the_later_one_superfluous_if_both_exhausted_the_same_need:
  fixes later :: "'e"
    and needServed excessive :: "'e \<Rightarrow> bool"
  assumes "needServed later"
    "\<forall> e. needServed e \<longrightarrow> excessive e"
  shows "excessive later"
  using assms by blast

lemma the_cost_of_a_customary_observance_does_not_by_itself_determine_a_disordered_intention:
  fixes observance :: "'e"
    and costly charitable disordered :: "'e \<Rightarrow> bool"
  assumes "costly observance"
    "charitable observance"
    "\<forall> e. charitable e \<longrightarrow> \<not> disordered e"
  shows "(costly observance \<and> \<not> disordered observance) \<and> \<not> (\<forall> e. costly e \<longrightarrow> disordered e)"
  using assms by blast

lemma a_simultaneous_claim_of_simple_and_displaying_excess_conflicts_only_if_applied_under_one_description:
  fixes cloth aromatics :: "'r"
    and simple ostentatious :: "'r \<Rightarrow> bool"
  assumes "simple cloth"
    "ostentatious aromatics"
    "\<forall> r. simple r \<longrightarrow> \<not> ostentatious r"
  shows "cloth \<noteq> aromatics"
  using assms by metis

lemma different_ends_for_two_items_allow_cost_in_one_and_simplicity_in_the_other:
  fixes spices cloth :: "'e"
    and necessary decent costlyPermitted :: "'e \<Rightarrow> bool"
  assumes "necessary spices"
    "decent cloth"
    "\<forall> e. necessary e \<longrightarrow> costlyPermitted e"
    "\<not> costlyPermitted cloth"
  shows "(costlyPermitted spices \<and> decent cloth) \<and> \<not> (\<forall> e. decent e \<longrightarrow> costlyPermitted e)"
  using assms by blast

lemma an_uninterpretable_narrative_detail_would_conflict_with_a_universal_claim_about_instruction:
  fixes detail :: "'f"
    and written instructive :: "'f \<Rightarrow> bool"
  assumes "written detail"
    "\<not> instructive detail"
  shows "\<not> (\<forall> f. written f \<longrightarrow> instructive f)"
  using assms by blast

lemma a_tomb_with_only_one_previous_occupant_rules_out_confusion_with_a_different_former_occupant:
  fixes christ :: "'p"
    and layThere :: "'p \<Rightarrow> bool"
  assumes "layThere christ"
    "\<forall> p. layThere p \<longrightarrow> p = christ"
  shows "layThere christ \<and> \<not> (\<exists> p. layThere p \<and> p \<noteq> christ)"
  using assms by blast

lemma the_explicit_reference_to_a_glorious_tomb_depends_on_the_latin_reading_of_isaiah:
  fixes rest burial :: "'r"
    and glorious :: "'r \<Rightarrow> bool"
  assumes "glorious rest"
    "rest = burial"
  shows "glorious burial"
  using assms by metis

lemma shared_status_as_consequences_of_adam_would_require_both_only_if_the_whole_group_had_to_be_accepted:
  fixes death dust :: "'f"
    and adamConsequence accepted :: "'f \<Rightarrow> bool"
  assumes "adamConsequence death \<and> adamConsequence dust"
    "accepted death"
    "\<forall> a b. adamConsequence a \<longrightarrow> adamConsequence b \<longrightarrow> accepted a \<longrightarrow> accepted b"
  shows "accepted dust"
  using assms by blast

lemma voluntary_acceptance_of_one_consequence_supplies_no_obligation_to_undergo_every_other_consequence:
  fixes death dissolution :: "'f"
    and accepted obscuresSign :: "'f \<Rightarrow> bool"
  assumes "accepted death"
    "obscuresSign dissolution"
    "\<forall> f. obscuresSign f \<longrightarrow> \<not> accepted f"
  shows "(accepted death \<and> \<not> accepted dissolution) \<and> death \<noteq> dissolution"
  using assms by metis

lemma an_invariable_rule_from_human_nature_to_actual_decay_would_give_the_objectors_conclusion:
  fixes body :: "'b"
    and human dead decays :: "'b \<Rightarrow> bool"
  assumes "human body"
    "dead body"
    "\<forall> b. human b \<longrightarrow> dead b \<longrightarrow> decays b"
  shows "decays body"
  using assms by blast

lemma a_natural_capacity_for_decay_can_remain_where_actual_decay_is_prevented:
  fixes body :: "'b"
    and dead liable decays :: "'b \<Rightarrow> bool"
  assumes "dead body"
    "liable body"
    "\<not> decays body"
  shows "(liable body \<and> \<not> decays body) \<and> \<not> (\<forall> b. dead b \<longrightarrow> decays b)"
proof -
  have limit: "\<not> (\<forall> b. dead b \<longrightarrow> decays b)" by (rule real_death_does_not_entail_the_putrefaction_that_normally_follows[where body=body and dead=dead and putrefies=decays, OF assms(1,3)])
  with assms(2,3) show ?thesis by blast
qed

lemma requiring_the_exemplar_to_share_every_prior_condition_would_require_decay_for_hope_after_decay:
  fixes ashes :: "'c"
    and recipientsHave exemplarHad hopedFor :: "'c \<Rightarrow> bool"
  assumes "recipientsHave ashes"
    "hopedFor ashes"
    "\<forall> c. recipientsHave c \<longrightarrow> hopedFor c \<longrightarrow> exemplarHad c"
  shows "exemplarHad ashes"
  using assms by blast

lemma the_exemplars_prior_bodily_state_need_not_bound_the_scope_of_the_agents_power:
  fixes tomb ashes :: "'c"
    and canRaise actualExample :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. canRaise c"
    "actualExample tomb"
    "\<not> actualExample ashes"
  shows "(actualExample tomb \<and> canRaise tomb \<and> canRaise ashes) \<and> \<not> (\<forall> c. canRaise c \<longrightarrow> actualExample c)"
  using assms by blast

lemma the_psalms_denial_of_corruption_is_compatible_with_death_on_damascenes_second_sense:
  fixes body :: "'b"
    and separated dissolved :: "'b \<Rightarrow> bool"
  assumes "separated body"
    "\<not> dissolved body"
  shows "(separated body \<and> \<not> dissolved body) \<and> \<not> (\<forall> b. separated b \<longleftrightarrow> dissolved b)"
  by (rule separation_of_soul_and_body_and_resolution_into_elements_are_distinct_claims_about_corruption[where body=body and separated=separated and dissolved=dissolved, OF assms(1-2)])

lemma three_named_days_and_nights_appear_to_conflict_with_one_full_day_and_two_nights_if_each_name_counts_a_whole:
  fixes fullDays :: "nat"
  assumes "fullDays = 3"
  shows "fullDays \<noteq> 1"
  using assms by arith

lemma three_calendar_days_can_be_inclusive_of_two_part_days_and_one_complete_day:
  fixes partialDates fullDates :: "nat"
  assumes "partialDates = 2"
    "fullDates = 1"
  shows "partialDates + fullDates = 3 \<and> fullDates < partialDates + fullDates"
  using assms by arith

lemma a_rising_exactly_halfway_through_the_second_night_would_leave_a_positive_remainder:
  fixes half elapsed total :: "nat"
  assumes "0 < half"
    "elapsed = half"
    "total = half + half"
  shows "elapsed < total"
  using assms by arith

lemma dawn_can_belong_to_night_in_one_description_and_day_in_another_without_locating_it_at_the_exact_midpoint:
  fixes dawn :: "'t"
    and dark light midpoint :: "'t \<Rightarrow> bool"
  assumes "dark dawn"
    "light dawn"
    "\<not> midpoint dawn"
  shows "(dark dawn \<and> light dawn) \<and> \<not> (\<forall> t. dark t \<longrightarrow> midpoint t)"
  using assms by blast

lemma assigning_victory_to_the_larger_count_would_make_two_nights_appear_to_outweigh_one_day:
  fixes days nights :: "nat"
    and signifiesVictory :: "bool"
  assumes "days = 1"
    "nights = 2"
    "signifiesVictory \<longrightarrow> nights < days"
  shows "\<not> signifiesVictory"
  using assms by arith

lemma one_saving_death_with_two_distinct_effects_gives_the_symbolic_ratio_between_light_and_darkness:
  fixes death spiritual bodily :: "'e"
    and overcomes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and signifiedByNight :: "'e \<Rightarrow> bool"
  assumes "overcomes death spiritual"
    "overcomes death bodily"
    "spiritual \<noteq> bodily"
    "signifiedByNight spiritual"
    "signifiedByNight bodily"
  shows "(\<exists> a b. a \<noteq> b \<and> overcomes death a \<and> overcomes death b) \<and> signifiedByNight spiritual \<and> signifiedByNight bodily"
proof -
  have effects: "(\<exists> a b. a \<noteq> b \<and> overcomes death a \<and> overcomes death b) \<and> \<not> (\<forall> a b. overcomes death a \<longrightarrow> overcomes death b \<longrightarrow> a = b)" by (rule augustines_one_death_and_two_deaths_distinguish_the_number_of_causes_from_the_number_of_effects[where death=death and spiritual=spiritual and bodily=bodily and overcomes=overcomes, OF assms(1-3)])
  with assms(4,5) show ?thesis by blast
qed

lemma the_augustinian_thirty_six_hour_convention_comprises_two_nights_and_one_daylight_period:
  fixes night daylight :: "nat"
  assumes "night = 12"
    "daylight = 12"
  shows "night + daylight + night = 36 \<and> night + daylight + night < 72"
  using assms by arith

end
