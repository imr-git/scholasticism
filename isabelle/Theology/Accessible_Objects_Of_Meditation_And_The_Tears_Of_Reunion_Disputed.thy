theory Accessible_Objects_Of_Meditation_And_The_Tears_Of_Reunion_Disputed
  imports Devotion_As_Readiness_And_Reciprocal_Nourishment_Disputed
begin

lemma one_distracting_reflection_refutes_an_unrestricted_claim_about_every_meditation:
  fixes meditation impedesDevotion :: "'a \<Rightarrow> bool"
    and distractingStudy :: "'a"
  assumes "meditation distractingStudy"
    "impedesDevotion distractingStudy"
  shows "\<not> (\<forall> a. meditation a \<longrightarrow> \<not> impedesDevotion a)"
  using assms by blast

lemma the_passion_example_challenges_a_uniform_increase_of_devotion_with_the_sublimity_of_what_is_considered:
  fixes sublimity elicitedDevotion :: "'a \<Rightarrow> nat"
    and divineGreatness passion :: "'a"
  assumes "sublimity passion < sublimity divineGreatness"
    "elicitedDevotion divineGreatness < elicitedDevotion passion"
  shows "\<not> (\<forall> a b. sublimity a < sublimity b \<longrightarrow> elicitedDevotion a < elicitedDevotion b)"
  using assms by (meson less_asym)

lemma the_objection_from_differences_among_people_targets_a_strict_ranking_of_devotion_by_contemplative_aptitude:
  fixes contemplativeAptitude observedDevotion :: "'p \<Rightarrow> nat"
    and firstPerson secondPerson :: "'p"
  assumes "contemplativeAptitude firstPerson < contemplativeAptitude secondPerson"
    "observedDevotion secondPerson < observedDevotion firstPerson"
  shows "\<not> (\<forall> p q. contemplativeAptitude p < contemplativeAptitude q \<longrightarrow> observedDevotion p < observedDevotion q)"
  using assms by (meson less_asym)

lemma the_psalms_fire_of_meditation_is_read_as_a_spiritual_ardor_leading_to_devotion:
  fixes meditates kindledSpirit devoted :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
  assumes "meditates worshipper"
    "\<forall> p. meditates p \<longrightarrow> kindledSpirit p"
    "\<forall> p. kindledSpirit p \<longrightarrow> devoted p"
  shows "devoted worshipper"
  using assms by blast

lemma the_matter_considered_can_distinguish_devotion_stirring_reflection_from_distraction:
  fixes considered stirsLove divertsAttention :: "'a \<Rightarrow> bool"
    and helpful distracting :: "'a"
  assumes "considered helpful"
    "stirsLove helpful"
    "considered distracting"
    "divertsAttention distracting"
  shows "(\<exists> a. considered a \<and> stirsLove a) \<and> (\<exists> a. considered a \<and> divertsAttention a)"
  using assms by blast

lemma a_sensible_mystery_of_christs_humanity_can_lead_the_worshipper_to_inward_reverence:
  fixes perceived evokesAttention :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and inwardReverence :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
    and sensibleMystery :: "'s"
  assumes "perceived worshipper sensibleMystery"
    "\<forall> p s. perceived p s \<longrightarrow> evokesAttention p s"
    "\<forall> p s. evokesAttention p s \<longrightarrow> inwardReverence p"
  shows "inwardReverence worshipper"
  using assms by (rule an_outward_sign_can_dispose_the_person_to_inward_reverence)

lemma knowledge_can_be_an_occasion_of_self_reliance_or_be_placed_at_the_service_of_devotion:
  fixes learned presumesSelfSufficiency entrustsKnowledgeToGod encouragedInDevotion :: "'p \<Rightarrow> bool"
    and scholar :: "'p"
  assumes "learned scholar"
    "entrustsKnowledgeToGod scholar"
    "\<forall> p. entrustsKnowledgeToGod p \<longrightarrow> \<not> presumesSelfSufficiency p"
    "\<forall> p. learned p \<longrightarrow> entrustsKnowledgeToGod p \<longrightarrow> encouragedInDevotion p"
  shows "encouragedInDevotion scholar \<and> \<not> presumesSelfSufficiency scholar"
  using assms by blast

lemma the_lamentations_objection_reaches_its_conclusion_only_by_excluding_joy_in_a_sorrowful_contemplation:
  fixes evokesSorrow evokesJoy :: "'c \<Rightarrow> bool"
    and passion :: "'c"
  assumes "evokesSorrow passion"
    "\<forall> c. evokesSorrow c \<longrightarrow> \<not> evokesJoy c"
  shows "\<not> evokesJoy passion"
  using assms by blast

lemma a_contrite_spirit_supplies_an_instance_of_sorrow_within_interior_sacrifice:
  fixes interiorSacrifice contrite afflicted :: "'a \<Rightarrow> bool"
    and spirit :: "'a"
  assumes "interiorSacrifice spirit \<and> contrite spirit"
    "\<forall> a. contrite a \<longrightarrow> afflicted a"
  shows "\<exists> a. interiorSacrifice a \<and> afflicted a"
  using assms by blast

lemma the_objection_from_tears_must_move_from_an_outward_sign_to_sorrow_and_then_exclude_joy:
  fixes weeps grieves rejoices :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
  assumes "weeps worshipper"
    "\<forall> p. weeps p \<longrightarrow> grieves p"
    "\<forall> p. grieves p \<longrightarrow> \<not> rejoices p"
  shows "\<not> rejoices worshipper"
  using assms by blast

lemma the_collect_asks_that_those_disciplined_by_fasting_may_rejoice_through_devotion:
  fixes disciplinedByFast gladnessRequested :: "'p \<Rightarrow> bool"
    and worshipper :: "'p"
  assumes "disciplinedByFast worshipper"
    "\<forall> p. disciplinedByFast p \<longrightarrow> gladnessRequested p"
  shows "\<exists> p. disciplinedByFast p \<and> gladnessRequested p"
  using assms by blast

lemma reflection_on_the_passion_can_give_occasion_for_sorrow_over_human_defect_and_joy_over_divine_kindness:
  fixes recallsDefect recallsDivineKindness givesGroundForSorrow givesGroundForJoy :: "'a \<Rightarrow> bool"
    and passion :: "'a"
  assumes "recallsDefect passion"
    "recallsDivineKindness passion"
    "\<forall> a. recallsDefect a \<longrightarrow> givesGroundForSorrow a"
    "\<forall> a. recallsDivineKindness a \<longrightarrow> givesGroundForJoy a"
  shows "givesGroundForSorrow passion \<and> givesGroundForJoy passion"
  using assms by blast

lemma the_contrite_worshipper_can_grieve_at_present_defects_and_rejoice_in_the_hope_of_aid:
  fixes hopesInDivineAid seesDefect rejoices grieves :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hopesInDivineAid person"
    "seesDefect person"
    "\<forall> p. hopesInDivineAid p \<longrightarrow> rejoices p"
    "\<forall> p. seesDefect p \<longrightarrow> grieves p"
  shows "rejoices person \<and> grieves person"
  using assms by (rule joy_in_divine_help_can_coexist_with_sorrow_over_ones_defects)

lemma tears_at_the_reunion_with_a_loved_one_defeat_a_universal_inference_from_tears_to_the_absence_of_joy:
  fixes weeps rejoices :: "'p \<Rightarrow> bool"
    and reunitedParent :: "'p"
  assumes "weeps reunitedParent"
    "rejoices reunitedParent"
  shows "\<not> (\<forall> p. weeps p \<longrightarrow> \<not> rejoices p)"
  using assms by blast

end
