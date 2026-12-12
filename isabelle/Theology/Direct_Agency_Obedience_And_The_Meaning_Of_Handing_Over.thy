theory Direct_Agency_Obedience_And_The_Meaning_Of_Handing_Over
  imports The_Two_Companions_And_The_Subject_Of_The_Passion
begin

lemma the_negative_in_john_excludes_other_agents_only_if_taking_life_is_used_in_one_unrestricted_sense:
  fixes takes directlyCauses :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. \<not> takes p"
    "\<forall> p. directlyCauses p \<longrightarrow> takes p"
  shows "\<not> (\<exists> p. directlyCauses p)"
  using assms by blast

lemma denying_that_life_was_taken_against_the_will_leaves_open_the_external_agents_role:
  fixes agent :: "'p"
    and causes againstWill :: "'p \<Rightarrow> bool"
  assumes "causes agent"
    "\<forall> p. \<not> againstWill p"
  shows "(causes agent \<and> \<not> againstWill agent) \<and> \<not> (\<forall> p. causes p \<longrightarrow> againstWill p)"
  using assms by blast

lemma the_unusual_features_of_the_narrative_exclude_ordinary_expectations_only_under_the_objects_generalization:
  fixes passion :: "'e"
    and externallyCaused usualCourse :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. externallyCaused e \<longrightarrow> usualCourse e"
    "\<not> usualCourse passion"
  shows "\<not> externallyCaused passion"
  using assms by blast

lemma the_centurions_report_joins_an_external_event_to_the_unusual_manner_of_christs_death:
  fixes passion :: "'e"
    and externallyCaused cryAttested takenAsSignOfWillingness :: "'e \<Rightarrow> bool"
  assumes "externallyCaused passion"
    "cryAttested passion"
    "\<forall> e. cryAttested e \<longrightarrow> takenAsSignOfWillingness e"
  shows "(externallyCaused passion \<and> takenAsSignOfWillingness passion) \<and> \<not> (\<forall> e. takenAsSignOfWillingness e \<longrightarrow> \<not> externallyCaused e)"
  using assms by blast

lemma identifying_all_external_force_with_an_unwilling_patient_would_conflict_with_augustines_voluntary_departure:
  fixes passion :: "'e"
    and externallyCaused willing :: "'e \<Rightarrow> bool"
  assumes "willing passion"
    "\<forall> e. externallyCaused e \<longrightarrow> \<not> willing e"
  shows "\<not> externallyCaused passion"
  using assms by blast

lemma external_force_on_the_body_and_voluntary_acceptance_can_belong_to_the_same_event:
  fixes passion :: "'e"
    and external bodilyPassive permits willing :: "'e \<Rightarrow> bool"
  assumes "external passion"
    "\<forall> e. external e \<longrightarrow> bodilyPassive e"
    "permits passion"
    "\<forall> e. permits e \<longrightarrow> willing e"
  shows "(bodilyPassive passion \<and> willing passion) \<and> \<not> (\<forall> e. bodilyPassive e \<longrightarrow> \<not> willing e)"
  using assms by blast

lemma lukes_prediction_assigns_the_action_to_agents_distinguished_from_its_recipient:
  fixes agent christ :: "'p"
    and actsUpon :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "actsUpon agent christ"
    "agent \<noteq> christ"
  shows "(\<exists> p. actsUpon p christ) \<and> \<not> (\<forall> p. actsUpon p christ \<longrightarrow> p = christ)"
  using assms by blast

lemma the_open_window_example_distinguishes_a_nonpreventing_person_from_the_direct_source_of_the_event:
  fixes occupant :: "'p"
    and rain :: "'e"
    and couldPrevent allows direct indirect :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "couldPrevent occupant rain"
    "allows occupant rain"
    "\<not> direct occupant rain"
    "\<forall> p e. couldPrevent p e \<longrightarrow> allows p e \<longrightarrow> indirect p e"
  shows "(indirect occupant rain \<and> \<not> direct occupant rain) \<and> \<not> (\<forall> p e. indirect p e \<longrightarrow> direct p e)"
  using assms by blast

lemma failure_to_find_a_command_yields_no_obedience_only_if_the_absence_is_established:
  fixes passion :: "'e"
    and commanded obedient :: "'e \<Rightarrow> bool"
  assumes "\<not> commanded passion"
    "\<forall> e. obedient e \<longrightarrow> commanded e"
  shows "\<not> obedient passion"
  using assms by blast

lemma a_command_to_lay_down_and_resume_life_can_be_fulfilled_without_prior_ignorance_in_the_son:
  fixes christ :: "'p"
    and receivesCommand understandsInAdvance learnsOnlyOnHearing :: "'p \<Rightarrow> bool"
  assumes "receivesCommand christ"
    "understandsInAdvance christ"
    "\<forall> p. learnsOnlyOnHearing p \<longrightarrow> \<not> understandsInAdvance p"
  shows "(receivesCommand christ \<and> \<not> learnsOnlyOnHearing christ) \<and> \<not> (\<forall> p. receivesCommand p \<longrightarrow> learnsOnlyOnHearing p)"
  using assms by blast

lemma understanding_the_necessity_of_a_command_as_compulsion_would_exclude_free_obedience:
  fixes passion :: "'e"
    and obeys compelled willing :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. obeys e \<longrightarrow> compelled e"
    "\<forall> e. compelled e \<longrightarrow> \<not> willing e"
    "willing passion"
  shows "\<not> obeys passion"
  using assms by blast

lemma the_obligation_of_the_precept_and_the_natural_recoil_can_accompany_the_freely_accepted_cup:
  fixes passion :: "'e"
    and recoils accepts rebels fulfillsCommand :: "'e \<Rightarrow> bool"
  assumes "recoils passion"
    "accepts passion"
    "\<forall> e. rebels e \<longrightarrow> \<not> accepts e"
    "\<forall> e. accepts e \<longrightarrow> fulfillsCommand e"
  shows "(recoils passion \<and> \<not> rebels passion) \<and> fulfillsCommand passion"
proof -
  have master: "(recoils passion \<and> \<not> rebels passion) \<and> \<not> (\<forall> e. recoils e \<longrightarrow> rebels e)" by (rule the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will[where passion=passion and recoils=recoils and accepts=accepts and rebels=rebels, OF assms(1-3)])
  with assms(2,4) show ?thesis by blast
qed

lemma a_higher_virtue_would_exclude_naming_a_lesser_one_only_on_a_rule_of_exclusive_attribution:
  fixes passion :: "'e"
    and charity obedience :: "'v"
    and higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and proceedsFrom :: "'e \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "proceedsFrom passion charity"
    "higher charity obedience"
    "\<forall> e a b. proceedsFrom e a \<longrightarrow> higher a b \<longrightarrow> \<not> proceedsFrom e b"
  shows "\<not> proceedsFrom passion obedience"
  using assms by blast

lemma love_of_the_one_who_commands_can_explain_obedience_which_fulfils_a_command_of_love:
  fixes passion :: "'e"
    and lovesFather obeys fulfillsLove :: "'e \<Rightarrow> bool"
  assumes "lovesFather passion"
    "\<forall> e. lovesFather e \<longrightarrow> obeys e"
    "\<forall> e. obeys e \<longrightarrow> fulfillsLove e"
  shows "(obeys passion \<and> fulfillsLove passion) \<and> \<not> (\<forall> e. fulfillsLove e \<longrightarrow> \<not> obeys e)"
  using assms by blast

lemma philippians_places_the_death_within_the_extent_of_obedience:
  fixes passion :: "'e"
    and facedDeath obeyed :: "'e \<Rightarrow> bool"
  assumes "facedDeath passion \<and> obeyed passion"
  shows "\<exists> e. facedDeath e \<and> obeyed e"
  using assms by blast

lemma deuteronomys_divine_justice_excludes_an_unjust_sense_of_handing_over_the_innocent:
  fixes father :: "'p"
    and unjust deliversInThisSense :: "'p \<Rightarrow> bool"
  assumes "\<not> unjust father"
    "\<forall> p. deliversInThisSense p \<longrightarrow> unjust p"
  shows "\<not> deliversInThisSense father"
  using assms by blast

lemma the_cruelty_of_exposing_an_unwilling_innocent_does_not_characterize_the_willing_offering:
  fixes offering :: "'e"
    and freelyOffered againstWill coercedDelivery :: "'e \<Rightarrow> bool"
  assumes "freelyOffered offering"
    "\<forall> e. freelyOffered e \<longrightarrow> \<not> againstWill e"
    "\<forall> e. coercedDelivery e \<longrightarrow> againstWill e"
  shows "\<not> againstWill offering \<and> \<not> coercedDelivery offering"
  using assms by blast

lemma self_offering_excludes_anothers_agency_only_under_a_uniqueness_assumption:
  fixes father son :: "'p"
    and gives :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "gives son son"
    "father \<noteq> son"
    "\<forall> a b p. gives a p \<longrightarrow> gives b p \<longrightarrow> a = b"
  shows "\<not> gives father son"
  using assms by blast

lemma one_divine_willing_and_a_human_willing_inspired_by_the_father_make_two_true_attributions_of_the_offering:
  fixes father son :: "'p"
    and divineAct humanAct :: "'a"
    and wills :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and inspires :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "wills father divineAct \<and> wills son divineAct"
    "inspires father humanAct"
    "\<forall> a. inspires father a \<longrightarrow> wills son a"
    "divineAct \<noteq> humanAct"
  shows "(\<exists> a. wills father a \<and> wills son a) \<and> wills son humanAct \<and> divineAct \<noteq> humanAct"
  using assms by blast

lemma a_condemnation_of_every_agent_described_as_handing_over_would_conflict_with_divine_justice:
  fixes father :: "'p"
    and handsOver blameworthy :: "'p \<Rightarrow> bool"
  assumes "\<not> blameworthy father"
    "\<forall> p. handsOver p \<longrightarrow> blameworthy p"
  shows "\<not> handsOver father"
  using assms by blast

lemma one_effect_reached_through_betrayal_does_not_transfer_the_goodness_of_its_end_to_the_betrayal:
  fixes passion betrayal :: "'a"
    and occurs wills prevents authors permits :: "'a \<Rightarrow> bool"
    and brings :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "wills passion"
    "occurs betrayal"
    "\<not> authors betrayal"
    "\<forall> a. wills a \<longrightarrow> authors a"
    "\<forall> a. prevents a \<longrightarrow> \<not> occurs a"
    "permits betrayal"
    "brings betrayal passion"
  shows "(brings betrayal passion \<and> passion \<noteq> betrayal) \<and> \<not> (\<forall> x y. brings x y \<longrightarrow> wills y \<longrightarrow> wills x)"
  by (rule the_betrayal_and_the_passion_can_differ_although_the_betrayal_brings_about_the_passion[where passion=passion and fault=betrayal and occurs=occurs and positiveWill=wills and prevents=prevents and authors=authors and permits=permits and brings=brings, OF assms(1-7)])

lemma romans_presents_the_son_as_given_for_beneficiaries_and_names_the_one_who_gives:
  fixes father son recipient :: "'p"
    and givesFor :: "'p \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<forall> p. givesFor father son p"
  shows "(\<exists> p. givesFor father son p) \<and> givesFor father son recipient"
  using assms by blast

end
