theory Subject_Gift_And_Intensity_Disputed
  imports Charity_As_Form_Disputed Charity_And_Growth
begin

lemma assigning_every_love_to_sense_appetite_would_put_charity_there:
  fixes love isSensitive :: "'a \<Rightarrow> bool"
    and charity :: "'a"
  assumes "love charity"
    "\<forall> a. love a \<longrightarrow> isSensitive a"
  shows "isSensitive charity"
  using assms by blast

lemma the_objection_about_reason_presumes_all_virtue_to_be_seated_in_reason_in_one_sense:
  fixes eminentVirtue virtue seatedInReason :: "'v \<Rightarrow> bool"
    and charity :: "'v"
  assumes "eminentVirtue charity"
    "\<forall> v. eminentVirtue v \<longrightarrow> virtue v"
    "\<forall> v. virtue v \<longrightarrow> seatedInReason v"
  shows "seatedInReason charity"
  using assms by blast

lemma general_direction_of_acts_fixes_a_subject_only_if_it_identifies_the_power_ordering_them:
  fixes directs :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and seatedIn :: "'v \<Rightarrow> 'p \<Rightarrow> bool"
    and charity :: "'v"
    and freeChoice :: "'p"
  assumes "\<forall> a. directs charity a"
    "\<forall> v. (\<forall> a. directs v a) \<longrightarrow> seatedIn v freeChoice"
  shows "seatedIn charity freeChoice"
  using assms by blast

lemma the_common_good_as_object_places_charity_in_will_under_an_appropriate_power_rule:
  fixes objectOf :: "'a \<Rightarrow> 'g"
    and intellectualGood :: "'g \<Rightarrow> bool"
    and inWill :: "'a \<Rightarrow> bool"
    and charity :: "'a"
  assumes "intellectualGood (objectOf charity)"
    "\<forall> a. intellectualGood (objectOf a) \<longrightarrow> inWill a"
  shows "inWill charity"
  using assms by blast

lemma the_range_limitation_applied_to_hope_also_excludes_sensory_appetite_as_subject_of_charity:
  fixes reaches :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and sensible :: "'g \<Rightarrow> bool"
    and concupiscible :: "'p"
    and divineGood :: "'g"
  assumes "\<forall> g. reaches concupiscible g \<longrightarrow> sensible g"
    "\<not> sensible divineGood"
  shows "\<not> reaches concupiscible divineGood"
  using assms by (rule divine_good_exceeds_the_scope_of_sense_appetite)

lemma a_relation_to_reason_through_the_will_does_not_make_human_reason_the_measure_of_charity:
  fixes inWill relatedToReason measuredByHumanReason :: "'v \<Rightarrow> bool"
    and charity :: "'v"
  assumes "inWill charity"
    "\<forall> v. inWill v \<longrightarrow> relatedToReason v"
    "\<not> measuredByHumanReason charity"
  shows "\<not> (\<forall> v. relatedToReason v \<longrightarrow> measuredByHumanReason v)"
  using assms by blast

lemma one_power_can_have_an_act_regarding_the_end_and_an_act_choosing_means:
  fixes powerOf :: "'a \<Rightarrow> 'p"
    and concernsMeans :: "'a \<Rightarrow> bool"
    and choice willingEnd :: "'a"
  assumes "powerOf choice = powerOf willingEnd"
    "concernsMeans choice \<and> \<not> concernsMeans willingEnd"
  shows "\<not> (\<forall> a b. powerOf a = powerOf b \<longrightarrow> (concernsMeans a \<longleftrightarrow> concernsMeans b))"
  using assms by blast

lemma the_dionysian_premise_gives_natural_charity_only_if_natural_love_is_identified_with_charity:
  fixes naturalLove charityFromNature :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "naturalLove person"
    "\<forall> p. naturalLove p \<longrightarrow> charityFromNature p"
  shows "charityFromNature person"
  using assms by blast

lemma supreme_lovableness_makes_divine_love_easiest_only_if_the_objects_rank_determines_a_finite_lovers_ease:
  fixes moreLovable easierForPerson :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and god finiteGood :: "'g"
  assumes "moreLovable god finiteGood"
    "\<forall> x y. moreLovable x y \<longrightarrow> easierForPerson x y"
  shows "easierForPerson god finiteGood"
  using assms by blast

lemma the_inference_from_first_timothy_to_acquired_charity_needs_to_make_a_preceding_act_the_cause_of_the_habit:
  fixes precedes accountsForHabit :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and preparation :: "'a"
    and charity :: "'h"
  assumes "precedes preparation charity"
    "\<forall> a h. precedes a h \<longrightarrow> accountsForHabit a h"
  shows "accountsForHabit preparation charity"
  using assms by blast

lemma the_gift_of_the_spirit_is_the_source_of_the_charity_poured_into_hearts_in_romans:
  fixes spiritGiven charityPouredIntoHeart :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "spiritGiven recipient"
    "\<forall> p. spiritGiven p \<longrightarrow> charityPouredIntoHeart p"
  shows "\<exists> p. spiritGiven p \<and> charityPouredIntoHeart p"
  using assms by blast

lemma a_supernatural_fellowship_requires_an_explanation_beyond_natural_love_of_the_divine_good:
  fixes withinNature producedByNature divineParticipation :: "'e \<Rightarrow> bool"
    and charity :: "'e"
  assumes "divineParticipation charity"
    "\<forall> e. divineParticipation e \<longrightarrow> \<not> withinNature e"
    "\<forall> e. producedByNature e \<longrightarrow> withinNature e"
  shows "\<not> producedByNature charity"
  using assms by (rule a_supernatural_effect_exceeds_unaided_natural_causation)

lemma the_object_most_lovable_in_itself_can_exceed_what_is_easiest_for_a_limited_recipient:
  fixes mostLovableInItself easiestForRecipient reachesWithoutHelp :: "'g \<Rightarrow> bool"
    and god :: "'g"
  assumes "mostLovableInItself god"
    "\<not> reachesWithoutHelp god"
    "\<forall> g. easiestForRecipient g \<longrightarrow> reachesWithoutHelp g"
  shows "\<not> (\<forall> g. mostLovableInItself g \<longrightarrow> easiestForRecipient g)"
  using assms by blast

lemma an_act_can_prepare_for_a_habit_without_producing_the_habit_by_its_own_power:
  fixes preparesFor producesUnaided :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and act :: "'a"
    and charity :: "'h"
  assumes "preparesFor act charity"
    "\<not> producesUnaided act charity"
  shows "\<not> (\<forall> a h. preparesFor a h \<longrightarrow> producesUnaided a h)"
  using assms by blast

lemma the_argument_from_the_talents_assumes_that_the_capacity_named_in_the_parable_is_purely_natural:
  fixes given measuredInParable naturalCapacity :: "'p \<Rightarrow> 'd"
    and recipient :: "'p"
  assumes "given recipient = measuredInParable recipient"
    "measuredInParable recipient = naturalCapacity recipient"
  shows "given recipient = naturalCapacity recipient"
  using assms by metis

lemma transferring_the_material_analogy_requires_a_common_measure_for_nature_and_charity:
  fixes isCompletionOf sharesMeasure :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and charity nature :: "'k"
  assumes "isCompletionOf charity nature"
    "\<forall> x y. isCompletionOf x y \<longrightarrow> sharesMeasure x y"
  shows "sharesMeasure charity nature"
  using assms by blast

lemma the_analogy_with_angels_needs_to_transfer_the_measure_of_a_gift_from_one_kind_of_recipient_to_another:
  fixes sharesBeatitude :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and fixedByNaturalCapacity :: "'k \<Rightarrow> bool"
    and angels humans :: "'k"
  assumes "fixedByNaturalCapacity angels"
    "sharesBeatitude angels humans"
    "\<forall> x y. sharesBeatitude x y \<longrightarrow> fixedByNaturalCapacity x \<longrightarrow> fixedByNaturalCapacity y"
  shows "fixedByNaturalCapacity humans"
  using assms by blast

lemma different_distributions_to_equally_endowed_recipients_refute_an_exclusive_natural_capacity_test:
  fixes naturalCapacity :: "'p \<Rightarrow> 'n"
    and gift :: "'p \<Rightarrow> 'd"
    and first second :: "'p"
  assumes "naturalCapacity first = naturalCapacity second"
    "gift first \<noteq> gift second"
  shows "\<not> (\<forall> x y. naturalCapacity x = naturalCapacity y \<longrightarrow> gift x = gift y)"
  using assms by (rule the_measure_of_a_gift_need_not_be_fixed_by_natural_capacity)

lemma a_gift_measured_by_preparation_can_vary_when_the_preparation_itself_is_given:
  fixes gift preparation :: "'p \<Rightarrow> 'd"
    and first second :: "'p"
  assumes "preparation first \<noteq> preparation second"
    "\<forall> p. gift p = preparation p"
  shows "gift first \<noteq> gift second"
  using assms by metis

lemma a_proportionality_rule_restricted_to_one_order_does_not_apply_to_nature_and_charity_when_the_orders_differ:
  fixes orderOf :: "'k \<Rightarrow> 'o"
    and proportionateUnderAnalogy :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and charity nature :: "'k"
  assumes "orderOf charity \<noteq> orderOf nature"
    "\<forall> x y. proportionateUnderAnalogy x y \<longrightarrow> orderOf x = orderOf y"
  shows "\<not> proportionateUnderAnalogy charity nature"
  using assms by blast

lemma a_difference_of_human_exertion_can_break_the_angelic_analogy_from_capacity_to_acts:
  fixes betterEndowed exertsMore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "betterEndowed first second"
    "\<not> exertsMore first second"
  shows "\<not> (\<forall> x y. betterEndowed x y \<longrightarrow> exertsMore x y)"
  using assms by blast

lemma unchanged_scope_excludes_growth_only_if_every_increase_requires_a_new_object_of_love:
  fixes loves :: "'s \<Rightarrow> 'o \<Rightarrow> bool"
    and increases :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and earlier later :: "'s"
  assumes "\<forall> x. loves later x \<longrightarrow> loves earlier x"
    "\<forall> s t. increases s t \<longrightarrow> (\<exists> x. loves s x \<and> \<not> loves t x)"
  shows "\<not> increases later earlier"
  using assms by blast

lemma being_highest_in_every_respect_would_exclude_a_higher_degree_of_charity:
  fixes hasHighestObject maximalDegree :: "'s \<Rightarrow> bool"
    and risesAbove :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and current :: "'s"
  assumes "hasHighestObject current"
    "\<forall> s. hasHighestObject s \<longrightarrow> maximalDegree s"
    "\<forall> s. maximalDegree s \<longrightarrow> (\<forall> t. \<not> risesAbove t s)"
  shows "\<forall> t. \<not> risesAbove t current"
  using assms by blast

lemma requiring_every_essential_change_to_replace_the_form_would_rule_out_growth_of_the_same_charity:
  fixes formOf :: "'s \<Rightarrow> 'f"
    and essentialGrowth :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and earlier later :: "'s"
  assumes "formOf earlier = formOf later"
    "\<forall> x y. essentialGrowth x y \<longrightarrow> formOf x \<noteq> formOf y"
  shows "\<not> essentialGrowth earlier later"
  using assms by blast

lemma augustines_sequence_of_increase_and_perfection_includes_a_stage_after_an_initial_charity:
  fixes advancesToward :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and beginning increased completeStage :: "'s"
  assumes "advancesToward beginning increased"
    "advancesToward increased completeStage"
  shows "\<exists> s. advancesToward beginning s \<and> advancesToward s completeStage"
  using assms by blast

lemma constant_extension_of_love_can_coexist_with_stronger_intensity:
  fixes loves :: "'s \<Rightarrow> 'o \<Rightarrow> bool"
    and stronger :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and earlier later :: "'s"
  assumes "\<forall> x. loves earlier x \<longleftrightarrow> loves later x"
    "stronger later earlier"
  shows "\<not> (\<forall> s t. (\<forall> x. loves s x \<longleftrightarrow> loves t x) \<longrightarrow> \<not> stronger t s)"
  using assms by blast

lemma a_common_highest_object_need_not_make_every_act_of_charity_maximal_in_intensity:
  fixes objectOf :: "'s \<Rightarrow> 'g"
    and stronger :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and earlier later :: "'s"
    and highest :: "'g"
  assumes "objectOf earlier = highest \<and> objectOf later = highest"
    "stronger later earlier"
  shows "\<exists> s t. objectOf s = objectOf t \<and> stronger t s"
  using assms by metis

lemma greater_presence_in_a_subject_can_preserve_the_identity_of_what_is_present:
  fixes formOf :: "'s \<Rightarrow> 'f"
    and moreDeeplyPresent :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and earlier later :: "'s"
  assumes "formOf earlier = formOf later"
    "moreDeeplyPresent later earlier"
  shows "\<not> (\<forall> s t. moreDeeplyPresent t s \<longrightarrow> formOf s \<noteq> formOf t)"
  using assms by blast

end
