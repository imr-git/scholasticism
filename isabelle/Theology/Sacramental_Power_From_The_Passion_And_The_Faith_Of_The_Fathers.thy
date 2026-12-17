theory Sacramental_Power_From_The_Passion_And_The_Faith_Of_The_Fathers
  imports Instrumental_Operation_And_The_Presence_Of_Grace
begin

lemma eliminating_own_and_received_power_excludes_a_spiritual_power_only_on_an_exhaustive_account_of_power:
  fixes element :: "'e"
    and ownSpiritual receivedSpiritual hasSpiritualPower :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. hasSpiritualPower x \<longrightarrow> ownSpiritual x \<or> receivedSpiritual x"
    "\<not> ownSpiritual element"
    "\<not> receivedSpiritual element"
  shows "\<not> hasSpiritualPower element"
  using assms by blast

lemma an_audible_utterance_can_move_the_understanding_through_its_origin_in_thought:
  fixes voice :: "'e"
    and expressesThought awakensUnderstanding permanentIntellectualForm :: "'e \<Rightarrow> bool"
  assumes "expressesThought voice"
    "\<forall> x. expressesThought x \<longrightarrow> awakensUnderstanding x"
    "\<not> permanentIntellectualForm voice"
  shows "awakensUnderstanding voice \<and> \<not> permanentIntellectualForm voice"
  by (rule an_instrumental_power_can_be_exercised_without_being_a_permanent_natural_form[where instrument=voice and movedByPrincipal=expressesThought and actsInstrumentally=awakensUnderstanding and permanentOwnForm=permanentIntellectualForm, OF assms(1-3)])

lemma exclusion_from_each_rank_would_eliminate_a_power_on_a_division_exhaustive_of_all_its_modes:
  fixes power :: "'e"
    and least middle highest existsAsGood :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. existsAsGood x \<longrightarrow> least x \<or> middle x \<or> highest x"
    "\<not> least power \<and> \<not> middle power \<and> \<not> highest power"
  shows "\<not> existsAsGood power"
  using assms by blast

lemma the_reduction_of_alteration_to_quality_distinguishes_referred_membership_from_proper_membership_in_a_genus:
  fixes alteration :: "'e"
    and quality :: "'g"
    and referred properlyIn :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "referred alteration quality"
    "\<not> properlyIn alteration quality"
  shows "\<not> (\<forall> x g. referred x g \<longrightarrow> properlyIn x g)"
  using assms by blast

lemma immediate_cessation_of_the_rite_tells_against_a_separately_created_and_enduring_power:
  fixes power :: "'e"
    and separatelyCreated persists :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. separatelyCreated x \<longrightarrow> persists x"
    "\<not> persists power"
  shows "\<not> separatelyCreated power"
  using assms by blast

lemma the_ministers_use_under_christs_blessing_supplies_the_occasion_of_an_instruments_power:
  fixes use finished :: "'u"
    and blessing applied acting :: "'u \<Rightarrow> bool"
  assumes "blessing use \<and> applied use"
    "\<forall> x. blessing x \<longrightarrow> applied x \<longrightarrow> acting x"
    "\<not> applied finished"
    "\<forall> x. acting x \<longrightarrow> applied x"
  shows "acting use \<and> \<not> acting finished"
  using assms by blast

lemma assigning_a_unique_subject_to_a_single_power_would_preclude_locating_it_separately_in_two_distinct_elements:
  fixes words matter :: "'e"
    and hasPower :: "'e \<Rightarrow> bool"
  assumes "words \<noteq> matter"
    "\<forall> x y. hasPower x \<longrightarrow> hasPower y \<longrightarrow> x = y"
  shows "\<not> (hasPower words \<and> hasPower matter)"
  using assms by blast

lemma two_constituents_of_one_rite_can_exercise_the_same_power_by_sharing_the_order_of_the_whole:
  fixes words matter :: "'e"
    and rite :: "'r"
    and belongs :: "'e \<Rightarrow> 'r \<Rightarrow> bool"
    and empowered :: "'r \<Rightarrow> bool"
    and shares :: "'e \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "belongs words rite \<and> belongs matter rite"
    "empowered rite"
    "\<forall> e r. belongs e r \<longrightarrow> empowered r \<longrightarrow> shares e r"
    "words \<noteq> matter"
  shows "(shares words rite \<and> shares matter rite) \<and> words \<noteq> matter"
  using assms by blast

lemma the_patristic_witnesses_supply_a_derivative_regenerative_power_of_the_baptismal_water:
  fixes washing :: "'u"
    and institutedByChrist regenerative cleansesHeart :: "'u \<Rightarrow> bool"
  assumes "institutedByChrist washing"
    "\<forall> u. institutedByChrist u \<longrightarrow> regenerative u"
    "\<forall> u. regenerative u \<longrightarrow> cleansesHeart u"
  shows "regenerative washing \<and> cleansesHeart washing"
  using assms by blast

lemma an_exclusive_allocation_of_bodily_and_spiritual_life_would_rule_out_a_role_for_the_incarnate_word_in_the_latter:
  fixes passion :: "'e"
    and belongsToFlesh givesSpiritualLife :: "'e \<Rightarrow> bool"
  assumes "belongsToFlesh passion"
    "\<forall> x. belongsToFlesh x \<longrightarrow> \<not> givesSpiritualLife x"
  shows "\<not> givesSpiritualLife passion"
  using assms by blast

lemma joining_and_separating_the_instruments_preserves_a_route_from_the_divinity_through_the_humanity_to_the_exterior_rite:
  fixes divinity humanity rite :: "'e"
    and moves :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and principalOfSpiritualLife :: "'e \<Rightarrow> bool"
  assumes "principalOfSpiritualLife divinity"
    "moves divinity humanity"
    "moves humanity rite"
  shows "principalOfSpiritualLife divinity \<and> (\<exists> x. moves divinity x \<and> moves x rite)"
proof -
  have mediation: "\<exists> x. moves divinity x \<and> moves x rite" by (rule a_joined_instrument_mediates_action_on_a_separate_instrument[where divinity=divinity and humanity=humanity and rite=rite and moves=moves, OF assms(2,3)])
  from assms(1) mediation show ?thesis by blast
qed

lemma the_extension_of_faith_to_several_mysteries_does_not_single_out_one_object_by_membership_alone:
  fixes passion other :: "'e"
    and believed :: "'e \<Rightarrow> bool"
  assumes "believed passion \<and> believed other"
    "other \<noteq> passion"
  shows "\<not> (\<forall> e. believed e \<longrightarrow> e = passion)"
  using assms by blast

lemma faith_can_unite_a_believer_to_many_mysteries_while_remission_has_a_specific_relation_to_the_passion:
  fixes passion :: "'e"
    and believed speciallyOrderedToRemission availableForRemission :: "'e \<Rightarrow> bool"
  assumes "believed passion"
    "speciallyOrderedToRemission passion"
    "\<forall> e. believed e \<longrightarrow> speciallyOrderedToRemission e \<longrightarrow> availableForRemission e"
  shows "\<exists> e. believed e \<and> speciallyOrderedToRemission e \<and> availableForRemission e"
  using assms by blast

lemma the_attribution_of_justification_to_the_resurrection_excludes_the_passion_only_if_its_source_is_unique_in_all_respects:
  fixes passion rising :: "'e"
    and bearsOnJustification :: "'e \<Rightarrow> bool"
  assumes "bearsOnJustification rising"
    "passion \<noteq> rising"
    "\<forall> x y. bearsOnJustification x \<longrightarrow> bearsOnJustification y \<longrightarrow> x = y"
  shows "\<not> bearsOnJustification passion"
  using assms by blast

lemma distinguishing_the_termini_of_justification_preserves_remission_through_the_passion_and_renewal_through_the_resurrection:
  fixes passion rising remission newLife :: "'e"
    and causes models :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<forall> e. e = passion \<or> e = rising \<longrightarrow> causes e remission \<and> causes e newLife"
    "models passion remission"
    "models rising newLife"
  shows "(causes passion newLife \<and> causes rising remission) \<and> models passion remission \<and> models rising newLife"
  by (rule remission_and_newness_of_life_have_distinct_exemplars_within_one_justification[where passion=passion and rising=rising and remission=remission and newLife=newLife and causes=causes and models=models, OF assms(1-3)])

lemma the_gloss_on_the_sleeping_adam_reads_the_flow_from_christs_side_in_relation_to_the_church:
  fixes water blood :: "'s"
    and baptism eucharist :: "'r"
    and evokes :: "'s \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "evokes water baptism"
    "evokes blood eucharist"
    "baptism \<noteq> eucharist"
  shows "\<exists> r s. r \<noteq> s \<and> evokes water r \<and> evokes blood s"
  using assms by blast

lemma identity_of_the_object_of_faith_would_transfer_sacramental_efficacy_if_that_efficacy_depended_on_the_object_alone:
  fixes old newState :: "'s"
    and faithObject :: "'s \<Rightarrow> 'e"
    and riteCauses :: "'s \<Rightarrow> bool"
  assumes "faithObject old = faithObject newState"
    "riteCauses newState"
    "\<forall> s t. faithObject s = faithObject t \<longrightarrow> (riteCauses s \<longleftrightarrow> riteCauses t)"
  shows "riteCauses old"
  using assms by blast

lemma the_future_passion_can_be_present_to_faith_before_an_exterior_instrument_can_draw_on_its_accomplishment:
  fixes earlier :: "'r"
    and signifiesFuture drawsOnAccomplished professesFaith :: "'r \<Rightarrow> bool"
  assumes "signifiesFuture earlier"
    "\<forall> r. signifiesFuture r \<longrightarrow> \<not> drawsOnAccomplished r"
    "\<forall> r. signifiesFuture r \<longrightarrow> professesFaith r"
  shows "professesFaith earlier \<and> \<not> drawsOnAccomplished earlier"
proof -
  have time: "\<not> drawsOnAccomplished earlier" by (rule faith_can_reach_a_future_event_without_an_earlier_external_rite_being_its_instrument[where oldRite=earlier and signifiesFuturePassion=signifiesFuture and instrumentalEffectFromPastPassion=drawsOnAccomplished, OF assms(1,2)])
  from time assms(1,3) show ?thesis by blast
qed

lemma applying_one_sense_of_sanctification_to_leviticus_would_infer_grace_from_the_consecration_of_aaron:
  fixes aaron :: "'p"
    and describedAsSanctified justified :: "'p \<Rightarrow> bool"
  assumes "describedAsSanctified aaron"
    "\<forall> p. describedAsSanctified p \<longrightarrow> justified p"
  shows "justified aaron"
  using assms by blast

lemma aarons_consecration_in_vestments_can_signify_the_passion_through_its_order_to_worship:
  fixes aaron :: "'p"
    and invested servesCult figuresPassion :: "'p \<Rightarrow> bool"
  assumes "invested aaron"
    "\<forall> p. invested p \<longrightarrow> servesCult p"
    "\<forall> p. servesCult p \<longrightarrow> figuresPassion p"
  shows "servesCult aaron \<and> figuresPassion aaron"
  using assms by blast

lemma bedes_equality_of_healing_in_the_two_rites_leaves_open_the_period_of_waiting_for_entrance:
  fixes ancestor :: "'p"
    and remedy cleansed rested awaiting entered :: "'p \<Rightarrow> bool"
  assumes "remedy ancestor \<and> rested ancestor"
    "\<forall> p. remedy p \<longrightarrow> cleansed p"
    "\<forall> p. rested p \<longrightarrow> awaiting p"
    "\<forall> p. awaiting p \<longrightarrow> \<not> entered p"
  shows "(cleansed ancestor \<and> rested ancestor \<and> awaiting ancestor \<and> \<not> entered ancestor) \<and> \<not> (\<forall> p. cleansed p \<longrightarrow> entered p)"
  by (rule bedes_expectant_rest_distinguishes_remission_from_immediate_entrance_into_heaven[where earlier=ancestor and remedy=remedy and cleansed=cleansed and rested=rested and awaiting=awaiting and entered=entered, OF assms(1-4)])

lemma abrahams_seal_and_the_positive_power_of_grace_exclude_the_proposed_split_between_merit_and_resistance:
  fixes before after :: "'s"
    and child :: "'p"
    and justByFaith circumcised sealed :: "'s \<Rightarrow> bool"
    and hasGrace canResist canMerit :: "'p \<Rightarrow> bool"
  assumes "justByFaith before \<and> \<not> circumcised before"
    "circumcised after"
    "\<forall> s. circumcised s \<longrightarrow> justByFaith before \<longrightarrow> sealed s"
    "hasGrace child"
    "\<forall> p. hasGrace p \<longrightarrow> canResist p \<and> canMerit p"
  shows "(sealed after \<and> \<not> (\<forall> s. justByFaith s \<longrightarrow> circumcised s)) \<and> (canMerit child \<and> canResist child)"
proof -
  note faithSeal = abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had[where earlier=before and later=after and justByFaith=justByFaith and circumcised=circumcised and sealed=sealed, OF assms(1-3)]
  from faithSeal assms(4,5) show ?thesis by blast
qed

lemma the_gloss_on_pauls_weak_elements_opposes_their_justificatory_power_to_the_effect_of_grace:
  fixes earlier :: "'r"
    and confersGrace fullyJustifies :: "'r \<Rightarrow> bool"
  assumes "\<not> fullyJustifies earlier"
    "\<forall> r. confersGrace r \<longrightarrow> fullyJustifies r"
  shows "\<not> confersGrace earlier"
  using assms by blast

lemma a_future_event_can_be_intended_while_its_date_precludes_efficient_action_through_an_earlier_exterior_rite:
  fixes earlierRite passion :: "'e"
    and date :: "'e \<Rightarrow> nat"
    and intended efficientSource :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "date earlierRite < date passion"
    "intended earlierRite passion"
    "\<forall> x y. efficientSource x y \<longrightarrow> date x \<le> date y"
  shows "(intended earlierRite passion \<and> \<not> efficientSource passion earlierRite) \<and> \<not> (\<forall> x y. intended x y \<longrightarrow> efficientSource y x)"
  using assms by (metis not_le)

end
