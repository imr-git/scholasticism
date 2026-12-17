theory Aquinas_TertiaPenanceAndVirtue
  imports Aquinas_TertiaEucharisticCelebration
begin

lemma the_acts_of_the_penitent_and_the_minister_express_two_distinct_sacred_realities:
  fixes confession absolution :: "'e"
    and conversion forgiveness :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "signifies confession conversion"
      "signifies absolution forgiveness"
      "conversion \<noteq> forgiveness"
  shows "(\<exists> x y. signifies confession x \<and> signifies absolution y \<and> x \<noteq> y)"
  using assms by blast

lemma the_sin_toward_which_penance_is_directed_is_distinct_from_the_act_employed_as_its_matter:
  fixes fault detestation :: "'e"
    and directedAgainst :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and employsAsMatter toBeUndone :: "'e \<Rightarrow> bool"
  assumes "employsAsMatter detestation"
      "directedAgainst detestation fault"
      "toBeUndone fault"
  shows "(\<exists> x y. employsAsMatter x \<and> directedAgainst x y \<and> toBeUndone y)"
  using assms by blast

lemma words_signifying_judicial_release_fit_a_sacrament_ordered_to_remission:
  fixes absolutionFormula :: "'e"
    and release :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and bringsAbout :: "'f \<Rightarrow> bool"
    and suitedAsForm :: "'e \<Rightarrow> bool"
  assumes "signifies absolutionFormula release"
      "bringsAbout release"
      "(\<forall> x y. signifies x y \<longrightarrow> bringsAbout y \<longrightarrow> suitedAsForm x)"
  shows "suitedAsForm absolutionFormula"
  using assms by blast

lemma a_gesture_denoting_a_fuller_gift_is_not_made_necessary_by_simple_remission:
  fixes penance :: "'e"
    and requiresImposition requiresFullerSign :: "'e \<Rightarrow> bool"
  assumes "\<not> requiresFullerSign penance"
      "(\<forall> x. requiresImposition x \<longrightarrow> requiresFullerSign x)"
  shows "\<not> requiresImposition penance"
  using assms by blast

lemma a_remedy_can_be_necessary_under_a_condition_without_being_unconditionally_necessary:
  fixes fallen preserved :: "'e"
    and seriousFault needsPenance :: "'e \<Rightarrow> bool"
  assumes "seriousFault fallen"
      "(\<forall> x. seriousFault x \<longrightarrow> needsPenance x)"
      "\<not> needsPenance preserved"
  shows "needsPenance fallen \<and> \<not> ((\<forall> x. needsPenance x))"
  using assms by blast

lemma spiritual_generation_and_a_remedy_after_a_fall_have_different_conditions_of_need:
  fixes intact :: "'e"
    and needsGeneration hasFallen needsRestoration :: "'e \<Rightarrow> bool"
  assumes "needsGeneration intact"
      "\<not> hasFallen intact"
      "(\<forall> x. needsRestoration x \<longrightarrow> hasFallen x)"
  shows "needsGeneration intact \<and> \<not> needsRestoration intact"
  using assms by blast

lemma natural_repentance_can_precede_the_institution_of_its_sacramental_form:
  fixes earlierAct :: "'e"
    and naturalRepentance prescribedSacramentalForm :: "'e \<Rightarrow> bool"
  assumes "naturalRepentance earlierAct"
      "\<not> prescribedSacramentalForm earlierAct"
  shows "\<not> ((\<forall> x. naturalRepentance x \<longrightarrow> prescribedSacramentalForm x))"
  using assms by blast

lemma ending_a_finite_satisfaction_is_compatible_with_continuing_to_reject_the_fault:
  fixes laterDay :: "'e"
    and stillRejectsFault hasCompletedSatisfaction owesFurtherPerformance :: "'e \<Rightarrow> bool"
  assumes "stillRejectsFault laterDay"
      "hasCompletedSatisfaction laterDay"
      "(\<forall> x. hasCompletedSatisfaction x \<longrightarrow> \<not> owesFurtherPerformance x)"
  shows "stillRejectsFault laterDay \<and> \<not> owesFurtherPerformance laterDay"
  using assms by blast

lemma continuous_habitual_disapproval_does_not_require_an_uninterrupted_conscious_act:
  fixes interval :: "'e"
    and habitualDisapproval presentlyThinkingOfFault attendingElsewhere :: "'e \<Rightarrow> bool"
  assumes "habitualDisapproval interval"
      "attendingElsewhere interval"
      "(\<forall> t. attendingElsewhere t \<longrightarrow> \<not> presentlyThinkingOfFault t)"
  shows "(\<exists> t. habitualDisapproval t \<and> \<not> presentlyThinkingOfFault t)"
  using assms by blast

lemma a_later_fall_does_not_by_itself_disprove_an_earlier_sincere_purpose:
  fixes first second :: "'e"
    and timeOf :: "'e \<Rightarrow> nat"
    and sincerelyRepents subsequentlyFalls accessibleToMercy :: "'e \<Rightarrow> bool"
  assumes "timeOf first < timeOf second"
      "sincerelyRepents first"
      "subsequentlyFalls second"
      "(\<forall> x. subsequentlyFalls x \<longrightarrow> accessibleToMercy x)"
  shows "sincerelyRepents first \<and> accessibleToMercy second \<and> timeOf first \<noteq> timeOf second"
  using assms by auto

lemma sorrow_for_a_past_act_can_be_voluntarily_ordered_to_its_amendment:
  fixes actOfPenance :: "'e"
    and sorrowsForFault intendsAmendment conformsToReason virtuousAct :: "'e \<Rightarrow> bool"
  assumes "sorrowsForFault actOfPenance"
      "intendsAmendment actOfPenance"
      "(\<forall> x. sorrowsForFault x \<longrightarrow> intendsAmendment x \<longrightarrow> conformsToReason x)"
      "(\<forall> x. conformsToReason x \<longrightarrow> virtuousAct x)"
  shows "virtuousAct actOfPenance"
  using assms by blast

lemma a_distinct_formal_object_can_distinguish_the_habit_of_penance:
  fixes penance otherHabit :: "'e"
    and formalObject :: "'e \<Rightarrow> 'f"
  assumes "formalObject penance \<noteq> formalObject otherHabit"
  shows "penance \<noteq> otherHabit"
  using assms by metis

lemma reparation_to_an_offended_party_places_penance_within_the_domain_of_justice:
  fixes actOfPenance :: "'e"
    and repairsOffense aimsAtRecompense belongsToJustice :: "'e \<Rightarrow> bool"
  assumes "repairsOffense actOfPenance"
      "(\<forall> x. repairsOffense x \<longrightarrow> aimsAtRecompense x)"
      "(\<forall> x. aimsAtRecompense x \<longrightarrow> belongsToJustice x)"
  shows "belongsToJustice actOfPenance"
  using assms by blast

lemma the_power_which_can_choose_amendment_is_the_subject_of_penance_as_virtue:
  fixes will sensitiveAppetite :: "'e"
    and canChooseAmendment seatOfPenitentialVirtue :: "'e \<Rightarrow> bool"
  assumes "canChooseAmendment will"
      "\<not> canChooseAmendment sensitiveAppetite"
      "(\<forall> x. seatOfPenitentialVirtue x \<longleftrightarrow> canChooseAmendment x)"
  shows "seatOfPenitentialVirtue will \<and> \<not> seatOfPenitentialVirtue sensitiveAppetite"
  using assms by blast

lemma initial_servile_fear_can_precede_the_filial_fear_immediately_ordered_to_reparation:
  fixes servile hope charity filial amendment :: "nat"
  assumes "servile < hope"
      "hope < charity"
      "charity < filial"
      "filial < amendment"
  shows "servile < filial \<and> charity < amendment"
  using assms by auto

lemma simultaneity_in_justification_does_not_exclude_an_order_of_explanation:
  fixes love penance :: "'e"
    and occursAt dependsOnPrior :: "'e \<Rightarrow> nat"
  assumes "occursAt love = occursAt penance"
      "dependsOnPrior love < dependsOnPrior penance"
  shows "occursAt love = occursAt penance \<and> love \<noteq> penance"
  using assms by auto

end
