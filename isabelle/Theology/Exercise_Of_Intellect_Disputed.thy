theory Exercise_Of_Intellect_Disputed
  imports Refusal_And_Remedy_Disputed Faith_Intellectual_Faults
begin

lemma the_reading_of_john_that_excuses_blindness_requires_the_excusing_kind_of_blindness:
  fixes blindness excuses culpable :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. blindness c \<longrightarrow> excuses c"
    "\<forall> c. excuses c \<longrightarrow> \<not> culpable c"
  shows "\<forall> c. blindness c \<longrightarrow> \<not> culpable c"
  using assms by blast

lemma the_isaiah_objection_reasons_from_a_penal_reading_of_the_particular_blindness:
  fixes punishment faultInSameRespect :: "'c \<Rightarrow> bool"
    and isaiahCase :: "'c"
  assumes "punishment isaiahCase"
    "\<forall> c. punishment c \<longrightarrow> \<not> faultInSameRespect c"
  shows "\<exists> c. punishment c \<and> \<not> faultInSameRespect c"
  using assms by blast

lemma liking_truth_would_exclude_voluntary_inattention_only_if_it_ruled_out_preferring_something_else:
  fixes lovesTruth voluntarilyTurnsAway faultOfInattention :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. lovesTruth p"
    "\<forall> p. lovesTruth p \<longrightarrow> \<not> voluntarilyTurnsAway p"
    "\<forall> p. faultOfInattention p \<longrightarrow> voluntarilyTurnsAway p"
  shows "\<forall> p. \<not> faultOfInattention p"
  using assms by blast

lemma gregorys_list_supplies_a_vicious_instance_of_what_he_calls_blindness:
  fixes namedAsEffectOfLust listedAsVice :: "'k \<Rightarrow> bool"
    and blindness :: "'k"
  assumes "namedAsEffectOfLust blindness"
    "\<forall> k. namedAsEffectOfLust k \<longrightarrow> listedAsVice k"
  shows "\<exists> k. namedAsEffectOfLust k \<and> listedAsVice k"
  using assms by blast

lemma an_inability_to_attend_removes_the_voluntary_omission_required_for_fault:
  fixes ableToAttend omitsVoluntarily culpableOmission :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> ableToAttend person"
    "\<forall> p. omitsVoluntarily p \<longrightarrow> ableToAttend p"
    "\<forall> p. culpableOmission p \<longrightarrow> omitsVoluntarily p"
  shows "\<not> culpableOmission person"
  using assms by blast

lemma loss_of_a_superadded_light_can_leave_the_natural_light_of_reason_present:
  fixes hasNaturalLight hasSuperaddedLight penalLoss :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasNaturalLight person"
    "penalLoss person"
    "\<forall> p. penalLoss p \<longrightarrow> \<not> hasSuperaddedLight p"
  shows "\<exists> p. hasNaturalLight p \<and> \<not> hasSuperaddedLight p"
  using assms by blast

lemma a_preferred_competing_object_can_draw_attention_away_from_a_truth_valued_in_itself:
  fixes prizes attends :: "'p \<Rightarrow> 'o \<Rightarrow> bool"
    and prefers :: "'p \<Rightarrow> 'o \<Rightarrow> 'o \<Rightarrow> bool"
    and person :: "'p"
    and truth rival :: "'o"
  assumes "prizes person truth"
    "prefers person rival truth"
    "\<forall> p x y. prefers p x y \<longrightarrow> \<not> attends p y"
  shows "\<exists> p x. prizes p x \<and> \<not> attends p x"
  using assms by blast

lemma uniqueness_of_every_opposite_would_identify_dullness_and_blindness:
  fixes opposed :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and gift dullness blindness :: "'k"
  assumes "opposed gift dullness"
    "opposed gift blindness"
    "\<forall> g x y. opposed g x \<longrightarrow> opposed g y \<longrightarrow> x = y"
  shows "dullness = blindness"
  using assms by blast

lemma using_one_broad_description_does_not_by_itself_identify_two_intellectual_defects:
  fixes defectiveUnderstanding :: "'k \<Rightarrow> bool"
    and dullness blindness :: "'k"
  assumes "defectiveUnderstanding dullness"
    "defectiveUnderstanding blindness"
    "\<forall> x y. defectiveUnderstanding x \<longrightarrow> defectiveUnderstanding y \<longrightarrow> x = y"
  shows "dullness = blindness"
  using assms by blast

lemma an_entirely_natural_reading_of_dullness_would_conflict_with_gregorys_vice_classification:
  fixes dullness purelyNatural vice :: "'c \<Rightarrow> bool"
    and instanceOfVice :: "'c"
  assumes "dullness instanceOfVice \<and> vice instanceOfVice"
    "\<forall> c. purelyNatural c \<longrightarrow> \<not> vice c"
  shows "\<not> (\<forall> c. dullness c \<longrightarrow> purelyNatural c)"
  using assms by blast

lemma gregory_assigns_different_characteristic_origins_to_the_two_intellectual_defects:
  fixes characteristicOrigin :: "'d \<Rightarrow> 'c"
    and dullness blindness :: "'d"
    and gluttony lust :: "'c"
  assumes "characteristicOrigin dullness = gluttony"
    "characteristicOrigin blindness = lust"
    "gluttony \<noteq> lust"
  shows "dullness \<noteq> blindness"
  using assms by metis

lemma the_collective_reply_recovers_a_positive_apprehension_in_a_case_of_difficulty:
  fixes difficult apprehends blindTo :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and truth :: "'t"
  assumes "difficult person truth"
    "apprehends person truth"
    "\<forall> p t. blindTo p t \<longrightarrow> \<not> apprehends p t"
  shows "difficult person truth \<and> \<not> blindTo person truth"
  using assms by (rule a_difficult_apprehension_differs_from_total_blindness)

lemma augustines_retraction_exhibits_some_true_knowledge_in_someone_without_the_purity_in_question:
  fixes pure :: "'p \<Rightarrow> bool"
    and knows :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and truth :: "'t"
  assumes "\<not> pure person"
    "knows person truth"
  shows "\<not> (\<forall> p t. knows p t \<longrightarrow> pure p)"
  using assms by blast

lemma the_objection_from_the_immateriality_of_intellect_needs_a_premise_identifying_impediment_with_direct_alteration:
  fixes bodily altersIntellect impedesAct :: "'c \<Rightarrow> bool"
    and condition :: "'c"
  assumes "bodily condition"
    "\<forall> c. bodily c \<longrightarrow> \<not> altersIntellect c"
    "\<forall> c. impedesAct c \<longrightarrow> altersIntellect c"
  shows "\<not> impedesAct condition"
  using assms by blast

lemma the_proximity_objection_transfers_an_order_of_nearness_to_an_order_of_impediment:
  fixes nearer obstructsMore :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and spiritual bodily :: "'c"
  assumes "nearer spiritual bodily"
    "\<forall> c d. nearer c d \<longrightarrow> obstructsMore c d"
  shows "obstructsMore spiritual bodily"
  using assms by blast

lemma gregorys_two_genealogies_do_not_require_identifying_their_effects:
  fixes assignedEffect :: "'c \<Rightarrow> 'd"
    and gluttony lust :: "'c"
    and dullness blindness :: "'d"
  assumes "assignedEffect gluttony = dullness"
    "assignedEffect lust = blindness"
    "dullness \<noteq> blindness"
  shows "assignedEffect gluttony \<noteq> assignedEffect lust"
  using assms by metis

lemma occasional_knowledge_is_compatible_with_an_impediment_on_another_occasion:
  fixes knowsTruth distracted :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and first later :: "'t"
  assumes "knowsTruth person first"
    "distracted person later"
    "\<forall> p t. distracted p t \<longrightarrow> \<not> knowsTruth p t"
  shows "\<exists> p t u. knowsTruth p t \<and> \<not> knowsTruth p u"
  using assms by blast

lemma an_impediment_to_using_intellect_can_act_through_competing_attention:
  fixes absorbed freeToAbstract studiesIntelligible :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "absorbed episode"
    "\<forall> e. absorbed e \<longrightarrow> \<not> freeToAbstract e"
    "\<forall> e. studiesIntelligible e \<longrightarrow> freeToAbstract e"
  shows "\<not> studiesIntelligible episode"
  using assms by (rule preoccupation_can_impede_intellectual_abstraction)

lemma drawing_attention_farther_away_can_reverse_the_proposed_order_of_impediment:
  fixes moreRemote drawsFarther obstructsMore :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and bodily spiritual :: "'c"
  assumes "moreRemote bodily spiritual"
    "\<forall> c d. moreRemote c d \<longrightarrow> drawsFarther c d"
    "\<forall> c d. drawsFarther c d \<longrightarrow> obstructsMore c d"
  shows "obstructsMore bodily spiritual"
  using assms by blast

end
