theory Repair_Liability_And_The_Object_Of_Deliberation
  imports The_Impaired_State_And_The_Antecedent_Knowledge_That_Changes_Attribution_Disputed Duration_Severity_And_The_Privation_Of_An_Infinite_Good Aquinas_ReasoningFromPrinciplesAndTestingConclusionsByReturnToThem Addition_Subtraction_And_Deliberate_Choice
begin

lemma a_valid_derivation_can_correct_a_learners_lack_of_assent_when_the_available_principle_is_preserved:
  fixes principle conclusion :: "'e"
    and retains lacks :: "'p"
    and step :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and trueOf :: "'e \<Rightarrow> bool"
    and accepts :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and canCorrectFrom :: "'p \<Rightarrow> 'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "reasoning_chain79 step principle conclusion"
    "trueOf principle"
    "\<forall> x y. step x y \<longrightarrow> trueOf x \<longrightarrow> trueOf y"
    "\<not> accepts retains conclusion"
    "accepts retains principle"
    "\<not> accepts lacks principle"
    "\<forall> p. accepts p principle \<longrightarrow> trueOf conclusion \<longrightarrow> canCorrectFrom p principle conclusion"
    "\<forall> p x y. canCorrectFrom p x y \<longrightarrow> accepts p x"
  shows "(trueOf conclusion \<and> \<not> accepts retains conclusion \<and> canCorrectFrom retains principle conclusion) \<and> \<not> canCorrectFrom lacks principle conclusion"
proof -
  note truth = a_sequence_of_valid_steps_from_an_understood_principle_preserves_truth_at_the_conclusion[where principle=principle and conclusion=conclusion and step=step and holds=trueOf, OF assms(1-3)]
  from truth assms(4-8) show ?thesis by blast
qed

lemma an_analogical_name_can_include_the_intended_measure_missed_by_a_lesser_fault_without_contravening_an_express_prohibition_or_omitting_a_due_act:
  fixes grave lesser :: "'a"
    and forbidden omitsDue missesMeasure namedFault :: "'a \<Rightarrow> bool"
  assumes "forbidden grave \<or> omitsDue grave"
    "\<forall> a. forbidden a \<or> omitsDue a \<longrightarrow> namedFault a"
    "\<not> forbidden lesser \<and> \<not> omitsDue lesser \<and> missesMeasure lesser"
    "\<forall> a. missesMeasure a \<longrightarrow> namedFault a"
  shows "(namedFault grave \<and> namedFault lesser) \<and> \<not> (\<forall> a. namedFault a \<longrightarrow> forbidden a \<or> omitsDue a)"
  using assms by blast

lemma the_temporal_liability_remaining_after_confession_does_not_change_the_kind_of_the_grave_act_whose_guilt_was_remitted:
  fixes act :: "'a"
    and graveObject lightObject forgiven temporalDebt lighterByResult :: "'a \<Rightarrow> bool"
  assumes "graveObject act"
    "\<forall> a. graveObject a \<longrightarrow> \<not> lightObject a"
    "forgiven act"
    "temporalDebt act"
    "\<forall> a. forgiven a \<longrightarrow> temporalDebt a \<longrightarrow> lighterByResult a"
  shows "(lighterByResult act \<and> \<not> lightObject act) \<and> \<not> (\<forall> a. lighterByResult a \<longrightarrow> lightObject a)"
  using assms by blast

lemma opposition_to_love_of_god_or_neighbor_and_failure_of_due_measure_without_either_opposition_distinguish_two_classes_of_objects:
  fixes falseOath injury idleSpeech :: "'a"
    and againstGod againstNeighbor lacksMeasure graveObject lesserObject :: "'a \<Rightarrow> bool"
  assumes "againstGod falseOath \<and> againstNeighbor injury"
    "\<forall> a. againstGod a \<or> againstNeighbor a \<longrightarrow> graveObject a"
    "lacksMeasure idleSpeech \<and> \<not> againstGod idleSpeech \<and> \<not> againstNeighbor idleSpeech"
    "\<forall> a. lacksMeasure a \<longrightarrow> \<not> againstGod a \<longrightarrow> \<not> againstNeighbor a \<longrightarrow> lesserObject a"
    "\<forall> a. lesserObject a \<longrightarrow> \<not> graveObject a"
  shows "(graveObject falseOath \<and> graveObject injury) \<and> (lesserObject idleSpeech \<and> \<not> graveObject idleSpeech)"
  using assms by blast

lemma the_end_acquired_through_repeated_small_choices_and_the_restraint_lost_by_repeating_them_are_distinct_steps:
  fixes first second :: "'p"
    and small serious :: "'a"
    and grows losesRestraint mayDisregard :: "'p \<Rightarrow> bool"
    and maySetAsEnd mayChoose :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "small \<noteq> serious"
    "grows first"
    "\<forall> p. grows p \<longrightarrow> maySetAsEnd p small"
    "losesRestraint second"
    "\<forall> p. losesRestraint p \<longrightarrow> mayDisregard p"
    "\<forall> p. mayDisregard p \<longrightarrow> mayChoose p serious"
  shows "(maySetAsEnd first small \<and> small \<noteq> serious) \<and> (mayDisregard second \<and> mayChoose second serious)"
  using assms by blast

lemma loss_of_the_divine_good_and_a_finite_positive_penalty_do_not_settle_whether_the_fire_is_incommensurable:
  fixes grave :: "'a"
    and turnsFromGod seeksFinite losesInfinite finitePositive unboundedPositive sensibleFire :: "'a \<Rightarrow> bool"
  assumes "turnsFromGod grave \<and> seeksFinite grave"
    "\<forall> a. turnsFromGod a \<longrightarrow> losesInfinite a"
    "\<forall> a. seeksFinite a \<longrightarrow> finitePositive a"
    "\<forall> a. finitePositive a \<longrightarrow> \<not> unboundedPositive a"
    "sensibleFire grave"
  shows "(losesInfinite grave \<and> sensibleFire grave \<and> \<not> unboundedPositive grave) \<and> \<not> (\<forall> a. losesInfinite a \<longrightarrow> unboundedPositive a)"
proof -
  note h = a_loss_measured_by_the_good_forgone_and_a_positive_penalty_measured_by_the_finite_choice_can_coexist[where act=grave and turnsFromGod=turnsFromGod and seeksFinite=seeksFinite and losesInfinite=losesInfinite and finitePositive=finitePositive and unboundedPositive=unboundedPositive, OF assms(1-4)]
  from h assms(4,5) show ?thesis by blast
qed

lemma being_cast_into_fire_and_losing_the_kingdom_can_be_distinguished_even_in_one_judgment_in_chrysostoms_homily:
  fixes condemned :: "'p"
    and loss flame :: "'e"
    and suffers :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and worse :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "suffers condemned flame"
    "\<forall> p. suffers p flame \<longrightarrow> suffers p loss"
    "worse loss flame"
    "\<forall> e. \<not> worse e e"
  shows "(suffers condemned loss \<and> suffers condemned flame) \<and> loss \<noteq> flame"
  using assms by metis

lemma unforeseen_impairment_and_informed_persistence_distinguish_the_effect_of_excess_from_the_attribution_of_choosing_it:
  fixes unaware experienced :: "'p"
    and excess repeated foreknows continues knowinglyAccepts :: "'p \<Rightarrow> bool"
  assumes "excess unaware \<and> \<not> foreknows unaware"
    "\<forall> p. knowinglyAccepts p \<longrightarrow> foreknows p"
    "repeated experienced"
    "\<forall> p. repeated p \<longrightarrow> foreknows p"
    "continues experienced"
    "\<forall> p. foreknows p \<longrightarrow> continues p \<longrightarrow> knowinglyAccepts p"
  shows "(excess unaware \<and> \<not> knowinglyAccepts unaware) \<and> knowinglyAccepts experienced \<and> \<not> (\<forall> p. excess p \<longrightarrow> knowinglyAccepts p)"
proof -
  note k = repeated_experience_bears_on_aquinass_judgment_through_the_knowledge_it_is_assumed_to_supply[where person=experienced and repeatedExperience=repeated and foreknows=foreknows and stillChooses=continues and knowinglyAccepts=knowinglyAccepts, OF assms(3-6)]
  from k assms(1,2) show ?thesis by blast
qed

lemma prolonged_light_anger_without_an_added_disorder_and_prolonged_anger_that_produces_grave_scandal_have_different_grounds:
  fixes privateAct scandalousAct :: "'a"
    and lasts lightObject graveScandal otherGrave grave :: "'a \<Rightarrow> bool"
  assumes "lasts privateAct \<and> lasts scandalousAct"
    "lightObject privateAct \<and> lightObject scandalousAct"
    "\<not> graveScandal privateAct \<and> graveScandal scandalousAct"
    "\<not> otherGrave privateAct"
    "\<forall> a. lightObject a \<longrightarrow> (grave a \<longleftrightarrow> graveScandal a \<or> otherGrave a)"
  shows "(lasts privateAct \<and> \<not> grave privateAct) \<and> (lasts scandalousAct \<and> grave scandalousAct) \<and> \<not> (\<forall> a. lasts a \<longrightarrow> grave a)"
  using assms by blast

lemma reversing_the_roles_of_idle_speech_and_a_grave_act_changes_which_wrong_the_further_intention_adds:
  fixes utterance act :: "'a"
    and lightObject graveObject graveEnd lesserEnd grave addedFault :: "'a \<Rightarrow> bool"
  assumes "lightObject utterance \<and> graveEnd utterance"
    "graveObject act \<and> lesserEnd act"
    "\<forall> a. graveEnd a \<longrightarrow> grave a"
    "\<forall> a. graveObject a \<longrightarrow> grave a"
    "\<forall> a. lesserEnd a \<longrightarrow> addedFault a"
    "\<forall> a. lightObject a \<longrightarrow> \<not> graveObject a"
  shows "(lightObject utterance \<and> grave utterance) \<and> (grave act \<and> addedFault act) \<and> utterance \<noteq> act"
  using assms by metis

lemma a_strict_comparison_of_remorse_leaves_open_a_tie_or_an_inequality_on_a_second_measure_of_pain:
  fixes grave light :: "'a"
    and remorse :: "'a \<Rightarrow> nat"
  assumes "remorse light < remorse grave"
  shows "(\<exists> measure :: 'a \<Rightarrow> nat. measure light = measure grave) \<and> (\<exists> measure :: 'a \<Rightarrow> nat. measure light < measure grave)"
proof
  show "\<exists>measure::'a \<Rightarrow> nat. measure light = measure grave"
    by (rule exI[where x="\<lambda>_. 0"], simp)
  show "\<exists>measure::'a \<Rightarrow> nat. measure light < measure grave"
    by (rule exI[where x=remorse], rule assms)
qed

lemma augustines_examples_of_alms_for_display_and_theft_for_alms_test_opposite_directions_of_the_relation_between_end_and_means:
  fixes gift taking :: "'a"
    and alms display disorder accessory theft mercifulAim justified :: "'a \<Rightarrow> bool"
  assumes "alms gift"
    "display gift"
    "\<forall> a. display a \<longrightarrow> disorder a"
    "\<forall> a. accessory a \<longrightarrow> \<not> disorder a"
    "theft taking \<and> mercifulAim taking"
    "\<forall> a. theft a \<longrightarrow> \<not> justified a"
  shows "((alms gift \<and> disorder gift) \<and> \<not> accessory gift) \<and> (mercifulAim taking \<and> \<not> justified taking) \<and> \<not> (\<forall> a. mercifulAim a \<longrightarrow> justified a)"
proof -
  note g = a_purpose_can_vitiate_a_materially_good_deed_by_supplying_a_specific_disorder_of_its_own[where gift=gift and alms=alms and display=display and specificDisorder=disorder and merelyAccessory=accessory, OF assms(1-4)]
  from g assms(5,6) show ?thesis by blast
qed

end
