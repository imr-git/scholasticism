theory Voluntary_Exercise_And_The_Offices_Of_One_Agent
  imports Lombard_Baptismal_Ministry_And_Confirmation_Arguments Lombard_Consent_And_Free_Judgment_Arguments The_Measure_Of_Deliberation_And_The_Revealed_Resurrection
begin

lemma teaching_and_learning_can_be_one_change_in_the_learner_while_a_choice_remains_in_its_own_agent:
  fixes teacher learner chooser :: "'p"
    and lesson choice :: "'e"
    and causes occursIn :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
    and learnedFrom :: "'p \<Rightarrow> 'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "learnedFrom learner teacher lesson"
    "\<forall> p q e. learnedFrom p q e \<longrightarrow> causes e q \<and> occursIn e p"
    "learner \<noteq> teacher"
    "\<forall> e p q. occursIn e p \<longrightarrow> occursIn e q \<longrightarrow> p = q"
    "causes choice chooser \<and> occursIn choice chooser"
  shows "(causes lesson teacher \<and> occursIn lesson learner \<and> \<not> occursIn lesson teacher) \<and> (causes choice chooser \<and> occursIn choice chooser) \<and> \<not> (\<forall> e p. causes e p \<longrightarrow> occursIn e p)"
  using assms by blast

lemma an_inherited_fault_referred_to_an_earlier_will_does_not_require_a_present_personal_choice_by_the_child:
  fixes child ancestor :: "'p"
    and carries exercises :: "'p \<Rightarrow> bool"
    and originatesIn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "carries child"
    "\<not> exercises child"
    "originatesIn child ancestor"
    "\<forall> p q. originatesIn p q \<longrightarrow> exercises q"
  shows "(carries child \<and> \<not> exercises child \<and> (\<exists> q. originatesIn child q \<and> exercises q)) \<and> child \<noteq> ancestor \<and> \<not> (\<forall> p. carries p \<longrightarrow> exercises p)"
  using assms by blast

lemma the_appetite_that_can_resist_a_command_and_the_bodily_instrument_that_executes_it_have_different_roles_under_governance:
  fixes appetite instrument :: "'p"
    and governed movesInOwnRight resistant merelyInstrument :: "'p \<Rightarrow> bool"
  assumes "governed appetite \<and> governed instrument"
    "resistant appetite"
    "\<forall> p. resistant p \<longrightarrow> movesInOwnRight p"
    "merelyInstrument instrument"
    "\<forall> p. merelyInstrument p \<longrightarrow> \<not> movesInOwnRight p"
  shows "(governed appetite \<and> movesInOwnRight appetite) \<and> (governed instrument \<and> \<not> resistant instrument) \<and> appetite \<noteq> instrument \<and> \<not> (\<forall> p. governed p \<longrightarrow> merelyInstrument p)"
  using assms by blast

lemma the_pauline_speaker_who_hates_the_movement_can_refuse_to_carry_it_out_while_still_failing_to_complete_the_good:
  fixes bound faithful :: "'p"
    and wills completes redeemed doesGood hatesMovement yields :: "'p \<Rightarrow> bool"
  assumes "wills bound \<and> \<not> completes bound"
    "\<not> redeemed bound"
    "wills faithful \<and> \<not> completes faithful"
    "redeemed faithful"
    "doesGood faithful"
    "hatesMovement faithful \<and> \<not> yields faithful"
  shows "(doesGood faithful \<and> hatesMovement faithful \<and> \<not> yields faithful) \<and> \<not> (\<forall> p. wills p \<longrightarrow> \<not> completes p \<longrightarrow> \<not> redeemed p) \<and> \<not> (\<forall> p. \<not> completes p \<longrightarrow> yields p)"
proof -
 note h = the_same_words_about_willing_and_perfecting_can_be_spoken_of_bondage_or_of_the_unfinished_healing_of_a_just_person[where unredeemed=bound and just=faithful and willsGood=wills and completesGood=completes and redeemed=redeemed and performsGood=doesGood, OF assms(1-5)]
 from h assms(3,5,6) show ?thesis by blast
qed

lemma augustines_later_reading_distinguishes_present_spiritual_resistance_from_the_absence_of_unruly_movement_in_the_resurrection:
  fixes now risen :: "'t"
    and spiritual fleshlyMotion resists masters :: "'t \<Rightarrow> bool"
  assumes "spiritual now \<and> fleshlyMotion now \<and> resists now"
    "\<forall> t. resists t \<longrightarrow> \<not> masters t"
    "spiritual risen \<and> \<not> fleshlyMotion risen"
  shows "(spiritual now \<and> fleshlyMotion now \<and> \<not> masters now) \<and> (spiritual risen \<and> \<not> fleshlyMotion risen) \<and> now \<noteq> risen \<and> \<not> (\<forall> t. spiritual t \<longrightarrow> \<not> fleshlyMotion t)"
  using assms by blast

lemma ability_to_suspend_a_false_judgment_gives_an_alternative_even_when_possession_of_the_correct_geometrical_result_is_not_obligatory:
  fixes silent assenting :: "'p"
    and knowsGeometry obliged assentsFalse couldSuspend incursError :: "'p \<Rightarrow> bool"
  assumes "\<not> knowsGeometry silent \<and> \<not> knowsGeometry assenting"
    "\<not> obliged silent \<and> \<not> obliged assenting"
    "\<not> assentsFalse silent \<and> assentsFalse assenting"
    "couldSuspend assenting"
    "\<forall> p. incursError p \<longleftrightarrow> assentsFalse p \<and> couldSuspend p"
  shows "(\<not> knowsGeometry silent \<and> \<not> obliged silent \<and> \<not> incursError silent) \<and> (\<not> obliged assenting \<and> incursError assenting) \<and> \<not> (\<forall> p. \<not> knowsGeometry p \<longrightarrow> incursError p)"
  using assms by blast

lemma the_two_grammatical_orders_for_thought_and_delight_do_not_divide_the_person_whose_senses_are_governed:
  fixes higher lower :: "'o"
    and adam eve :: "'p"
    and bearer :: "'o \<Rightarrow> 'p"
    and attends :: "'o \<Rightarrow> bool"
    and judged governs :: "'p \<Rightarrow> bool"
  assumes "adam \<noteq> eve"
    "bearer higher = bearer lower"
    "attends higher"
    "\<not> attends lower"
    "judged (bearer lower)"
    "governs (bearer higher)"
  shows "(higher \<noteq> lower \<and> bearer higher = bearer lower \<and> adam \<noteq> eve) \<and> (judged (bearer higher) \<and> governs (bearer lower)) \<and> \<not> (judged (bearer lower) \<and> \<not> judged (bearer higher))"
proof -
 note h = the_two_historical_persons_in_the_garden_do_not_supply_two_personal_bearers_for_the_two_offices_of_one_reason[where higher=higher and lower=lower and adam=adam and eve=eve and bearer=bearer and attendsEternal=attends and underJudgment=judged, OF assms(1-5)]
 from h assms(6) show ?thesis by metis
qed

lemma an_equal_elapsed_interval_can_contain_voluntary_retention_in_one_case_and_unwanted_intrusion_in_another:
  fixes welcomes resists :: "'e"
    and duration :: "'e \<Rightarrow> nat"
    and lingers plan grave entertains :: "'e \<Rightarrow> bool"
  assumes "lingers welcomes"
    "\<not> plan welcomes"
    "\<forall> e. lingers e \<longrightarrow> grave e"
    "\<not> entertains resists"
    "\<forall> e. grave e \<longrightarrow> entertains e"
    "duration welcomes = duration resists"
    "\<not> plan resists"
  shows "(entertains welcomes \<and> \<not> entertains resists) \<and> (\<not> plan welcomes \<and> \<not> plan resists) \<and> \<not> (\<forall> x y. duration x = duration y \<longrightarrow> (grave x \<longleftrightarrow> grave y))"
proof -
 note h = the_duration_of_an_unwanted_motion_and_the_choice_to_dwell_on_it_can_be_separated_while_outward_execution_is_absent[where retained=welcomes and resisted=resists and duration=duration and lingers=lingers and plan=plan and grave=grave and deliberatelyEntertains=entertains, OF assms(1-7)]
 from h assms(4,5) show ?thesis by blast
qed

lemma a_resolve_to_act_if_an_opportunity_comes_can_belong_to_higher_judgment_before_it_is_executed:
  fixes resolved :: "'a"
    and ready decides grave imputed opportunity performs commands :: "'a \<Rightarrow> bool"
  assumes "ready resolved"
    "\<forall> a. ready a \<longrightarrow> decides a"
    "\<forall> a. decides a \<longrightarrow> grave a"
    "\<forall> a. decides a \<longrightarrow> imputed a"
    "\<not> opportunity resolved"
    "\<forall> a. performs a \<longrightarrow> opportunity a"
    "\<forall> a. decides a \<longrightarrow> commands a"
  shows "(commands resolved \<and> imputed resolved \<and> \<not> performs resolved) \<and> (\<exists> a. ready a \<and> \<not> performs a) \<and> \<not> (\<forall> a. imputed a \<longrightarrow> performs a)"
proof -
 note h = readiness_to_act_as_soon_as_the_opportunity_is_present_can_be_imputable_before_the_essential_outward_condition_is_met[where resolved=resolved and ready=ready and higherAssents=decides and grave=grave and imputed=imputed and opportunity=opportunity and performs=performs, OF assms(1-6)]
 from h assms(7) show ?thesis by blast
qed

lemma augustines_account_of_the_lords_prayer_includes_former_grave_deeds_when_the_speaker_has_turned_and_forgives_another:
  fixes speaker :: "'p"
    and light former :: "'f"
    and small grave :: "'f \<Rightarrow> bool"
    and turned pardoned :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and prays forgives :: "'p \<Rightarrow> bool"
  assumes "prays speaker \<and> forgives speaker"
    "small light"
    "grave former \<and> turned speaker former"
    "\<forall> f. grave f \<longrightarrow> \<not> small f"
    "\<forall> p f. prays p \<longrightarrow> forgives p \<longrightarrow> (small f \<or> turned p f) \<longrightarrow> pardoned p f"
  shows "(pardoned speaker light \<and> pardoned speaker former \<and> \<not> small former) \<and> light \<noteq> former \<and> \<not> (\<forall> f. pardoned speaker f \<longrightarrow> small f)"
  using assms by blast

lemma the_conditional_consequence_for_the_unpardoned_person_supplies_a_mortal_fault_only_with_the_further_premise_about_condemnation:
  fixes agent :: "'p"
    and thought :: "'e"
    and chosen plans :: "'e \<Rightarrow> bool"
    and bearer :: "'e \<Rightarrow> 'p"
    and pardoned liable hasMortalFault :: "'p \<Rightarrow> bool"
  assumes "chosen thought \<and> \<not> plans thought"
    "bearer thought = agent"
    "\<forall> e. chosen e \<longrightarrow> \<not> pardoned (bearer e) \<longrightarrow> liable (bearer e)"
    "\<forall> p. pardoned p \<longrightarrow> \<not> liable p"
    "\<forall> p. liable p \<longrightarrow> hasMortalFault p"
  shows "(\<not> pardoned agent \<longrightarrow> hasMortalFault agent) \<and> (pardoned agent \<longrightarrow> \<not> liable agent) \<and> (\<not> liable agent \<longleftrightarrow> pardoned agent) \<and> \<not> (\<forall> e. chosen e \<longrightarrow> plans e)"
proof -
 note h = unless_the_mediators_grace_remits_the_chosen_inward_fault_the_consequence_attaches_to_the_whole_unpardoned_person[where agent=agent and thought=thought and chosen=chosen and makesPlan=plans and belongsTo=bearer and pardoned=pardoned and liable=liable, OF assms(1-4)]
 from h assms(5) show ?thesis by blast
qed

lemma the_pleasure_in_listening_to_music_can_assist_its_own_operation_and_interrupt_attention_to_an_argument:
  fixes listening reasoning :: "'a"
    and music :: "'p"
    and proper toHand :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and aids impedes :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "proper music listening"
    "toHand music reasoning"
    "impedes music reasoning"
    "\<forall> p a. proper p a \<longrightarrow> aids p a"
    "\<forall> p a. impedes p a \<longrightarrow> \<not> aids p a"
  shows "(aids music listening \<and> impedes music reasoning) \<and> listening \<noteq> reasoning \<and> \<not> (\<forall> p a. toHand p a \<longrightarrow> aids p a)"
  using assms by blast

lemma contemplating_the_eternal_measure_and_consulting_it_on_another_matter_can_have_different_objects_in_one_intellect:
  fixes vision consultationAct :: "'a"
    and eternal deed :: "'o"
    and objectOf :: "'a \<Rightarrow> 'o"
    and measures :: "'o \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "objectOf vision = eternal"
    "objectOf consultationAct = deed \<and> measures eternal consultationAct"
    "eternal \<noteq> deed"
  shows "(objectOf vision = eternal \<and> measures eternal consultationAct \<and> objectOf consultationAct \<noteq> eternal) \<and> vision \<noteq> consultationAct \<and> \<not> (\<forall> a. measures eternal a \<longrightarrow> objectOf a = eternal)"
using assms by metis

lemma the_resurrection_confessed_of_christ_refutes_a_universal_denial_before_the_separate_question_about_the_hearers_deliberation_is_asked:
  fixes hearer christ :: "'p"
    and denial :: "'c"
    and first considered :: "'t"
    and died rises baptized :: "'p \<Rightarrow> bool"
    and holds :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and correct :: "'c \<Rightarrow> bool"
    and consulted persists serious :: "'t \<Rightarrow> bool"
  assumes "baptized hearer"
    "holds hearer denial"
    "correct denial \<longleftrightarrow> (\<forall> x. died x \<longrightarrow> \<not> rises x)"
    "died christ"
    "rises christ"
    "\<not> consulted first"
    "consulted considered \<and> persists considered"
    "\<forall> t. serious t \<longleftrightarrow> consulted t \<and> persists t"
  shows "(baptized hearer \<and> holds hearer denial \<and> \<not> correct denial) \<and> (\<not> serious first \<and> serious considered) \<and> first \<noteq> considered"
proof -
 note h = an_error_about_the_dead_among_the_baptized_corinthians_can_be_corrected_by_the_truth_they_already_confess_about_christ[where hearer=hearer and christ=christ and general=denial and died=died and rises=rises and baptized=baptized and holdsJudgment=holds and correct=correct, OF assms(1-5)]
 from h assms(6-8) show ?thesis by blast
qed

lemma reversing_the_genitive_of_thought_and_delight_changes_which_term_is_the_head_while_leaving_the_inward_scene_possible:
  fixes printed other :: "'w"
    and delight thought :: "'x"
    and head dependent :: "'w \<Rightarrow> 'x"
    and inward :: "'w \<Rightarrow> bool"
  assumes "head printed = delight \<and> dependent printed = thought"
    "head other = thought \<and> dependent other = delight"
    "delight \<noteq> thought"
    "inward printed \<and> inward other"
  shows "(head printed = dependent other \<and> dependent printed = head other) \<and> (head printed \<noteq> head other \<and> printed \<noteq> other) \<and> (inward printed \<and> inward other)"
using assms by metis

lemma disturbance_of_a_directed_movement_can_preserve_the_orientation_whose_complete_loss_marks_the_graver_case:
  fixes disturbed turnedAway :: "'a"
    and disordered remainsDirected principleLost :: "'a \<Rightarrow> bool"
  assumes "disordered disturbed \<and> remainsDirected disturbed"
    "principleLost turnedAway"
    "\<forall> a. principleLost a \<longleftrightarrow> \<not> remainsDirected a"
  shows "(disordered disturbed \<and> \<not> principleLost disturbed) \<and> (principleLost turnedAway \<and> \<not> remainsDirected turnedAway) \<and> disturbed \<noteq> turnedAway \<and> \<not> (\<forall> a. disordered a \<longrightarrow> principleLost a)"
  using assms by blast

end
