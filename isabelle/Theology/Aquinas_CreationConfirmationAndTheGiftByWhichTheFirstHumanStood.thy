theory Aquinas_CreationConfirmationAndTheGiftByWhichTheFirstHumanStood
  imports Aquinas_EvesReplyTheReversalOfAugustinesQuotationAndTheLimitsOfAssent Lombard_Consent_And_Free_Judgment_Arguments
begin

lemma the_distinct_bodily_offices_of_the_first_and_last_adams_do_not_exhaust_the_spiritual_predicates_of_their_souls:
  fixes adam christ :: "'person"
    and animalBody gloriousBody soulInGrace :: "'person \<Rightarrow> bool"
  assumes "animalBody adam \<and> \<not> gloriousBody adam"
    "gloriousBody christ"
    "soulInGrace adam"
  shows "adam \<noteq> christ \<and> \<not> (\<forall> x. soulInGrace x \<longrightarrow> gloriousBody x)"
  using assms by blast

lemma ambrosiasters_denial_at_the_opening_of_question_123_concerns_the_gift_as_it_is_now_given_to_believers:
  fixes ancient :: "'person"
    and SpiritWith fullAdoption :: "'person \<Rightarrow> bool"
  assumes "SpiritWith ancient \<and> \<not> fullAdoption ancient"
    "\<forall> x. fullAdoption x \<longrightarrow> SpiritWith x"
  shows "(\<exists> x. SpiritWith x \<and> \<not> fullAdoption x) \<and> \<not> (\<forall> x. SpiritWith x \<longleftrightarrow> fullAdoption x) \<and> (\<forall> x. \<not> SpiritWith x \<longrightarrow> \<not> fullAdoption x)"
  using assms by blast

lemma showing_what_a_free_will_can_do_before_confirmation_does_not_locate_every_gracious_gift_after_the_exercise_of_that_will:
  fixes trial confirmed :: "'stage"
    and freeExercise helpGiven confirmedGift :: "'stage \<Rightarrow> bool"
  assumes "freeExercise trial \<and> helpGiven trial \<and> \<not> confirmedGift trial"
    "confirmedGift confirmed"
  shows "(helpGiven trial \<and> trial \<noteq> confirmed) \<and> \<not> (\<forall> s. freeExercise s \<longrightarrow> \<not> helpGiven s)"
  using assms by blast

lemma the_grace_of_creation_taken_on_its_own_supports_standing_and_resistance_in_lombards_comparison_without_the_further_principle_of_merit:
  fixes original :: "'stage"
    and uncorrupt upright sound vigorous stands resists advances merits further :: "'stage \<Rightarrow> bool"
  assumes "uncorrupt original \<and> upright original \<and> sound original \<and> vigorous original"
    "\<forall> s. uncorrupt s \<longrightarrow> upright s \<longrightarrow> sound s \<longrightarrow> vigorous s \<longrightarrow> stands s"
    "\<not> further original"
    "\<forall> s. advances s \<longrightarrow> further s"
    "\<forall> s. merits s \<longrightarrow> advances s"
    "\<forall> s. stands s \<longrightarrow> resists s"
  shows "(stands original \<and> resists original) \<and> \<not> merits original \<and> \<not> (\<forall> s. stands s \<longrightarrow> merits s)"
  using the_integrity_of_the_original_faculties_can_supply_the_ability_to_live_without_sin_without_supplying_meritorious_advance[where original=original and freeFromCorruption=uncorrupt and upright=upright and sound=sound and vigorous=vigorous and stands=stands and resists=resists and advances=advances and merits=merits and further=further, OF assms] by blast

lemma the_consent_of_an_existing_recipient_requires_existence_at_the_time_of_consent_without_requiring_an_earlier_instant_of_existence:
  fixes existsAt consents :: "nat \<Rightarrow> bool"
  assumes "existsAt 0 \<and> consents 0"
    "\<forall> t. consents t \<longrightarrow> existsAt t"
  shows "(consents 0 \<and> existsAt 0) \<and> \<not> (\<forall> t. consents t \<longrightarrow> (\<exists> n. n < t \<and> existsAt n))"
  using assms by auto

lemma a_greater_difference_of_grade_does_not_entail_a_greater_interval_between_nature_and_grace:
  fixes creation glory firstDifference secondDifference :: "nat"
  assumes "creation < glory"
    "secondDifference < firstDifference"
  shows "(secondDifference < firstDifference \<and> creation - creation < glory - creation) \<and> \<not> (glory - creation \<le> creation - creation)"
  using assms by arith

lemma augustines_creation_of_the_holy_angels_with_a_good_will_transfers_to_adam_only_with_an_added_principle_about_their_order_to_grace:
  fixes holyAngel adam :: "'being"
    and creation gift :: "'being \<Rightarrow> nat"
    and sameOrder :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "gift holyAngel = creation holyAngel"
    "sameOrder holyAngel adam"
    "\<forall> a b. sameOrder a b \<longrightarrow> gift a = creation a \<longrightarrow> gift b = creation b"
  shows "(gift holyAngel = creation holyAngel \<and> gift adam = creation adam) \<and> \<not> (creation adam < gift adam)"
  using assms by auto

lemma loss_of_original_subordination_while_the_natural_powers_remain_excludes_an_exclusively_natural_ground_for_that_order:
  fixes first fallen :: "'stage"
    and naturalPowers obedience dueToNature gracious :: "'stage \<Rightarrow> bool"
  assumes "naturalPowers first \<and> naturalPowers fallen \<and> obedience first \<and> \<not> obedience fallen"
    "dueToNature first \<longrightarrow> naturalPowers fallen \<longrightarrow> obedience fallen"
    "\<forall> s. obedience s \<longrightarrow> dueToNature s \<or> gracious s"
  shows "(\<not> dueToNature first \<and> gracious first) \<and> first \<noteq> fallen"
  using original_subordination_requires_a_supernatural_gift[where adam=first and completeOrder=obedience and naturallySufficient=dueToNature and grace=gracious] assms by blast

lemma the_concurrent_loss_of_grace_and_bodily_obedience_in_augustines_narrative_requires_a_causal_premise_to_explain_the_original_order:
  fixes beginning fall :: "'stage"
    and ordered gracePresent shame :: "'stage \<Rightarrow> bool"
  assumes "ordered beginning \<and> \<not> ordered fall \<and> shame fall"
    "\<not> gracePresent fall"
    "\<forall> s. ordered s \<longrightarrow> gracePresent s"
  shows "(gracePresent beginning \<and> \<not> gracePresent fall) \<and> beginning \<noteq> fall \<and> shame fall"
  using assms by blast

lemma the_origin_of_animal_bodily_life_in_adam_and_of_glorified_bodily_life_in_christ_leave_room_for_a_spiritually_living_soul_in_adam:
  fixes adam christ :: "'person"
    and beginsAnimal beginsGlory hasGrace :: "'person \<Rightarrow> bool"
  assumes "beginsAnimal adam \<and> \<not> beginsGlory adam \<and> beginsGlory christ"
    "hasGrace adam"
  shows "(beginsAnimal adam \<and> beginsGlory christ \<and> hasGrace adam) \<and> \<not> (\<forall> x. \<not> beginsGlory x \<longrightarrow> \<not> hasGrace x)"
  using assms by blast

lemma simeons_receiving_the_spirit_for_holiness_does_not_entail_the_postpaschal_mode_whose_recipient_passes_to_heaven_at_death:
  fixes simeon :: "'person"
    and spiritWith fullMode inheritsImmediately :: "'person \<Rightarrow> bool"
  assumes "spiritWith simeon"
    "\<not> inheritsImmediately simeon"
    "\<forall> x. fullMode x \<longrightarrow> inheritsImmediately x"
  shows "(spiritWith simeon \<and> \<not> fullMode simeon) \<and> \<not> (\<forall> x. spiritWith x \<longrightarrow> inheritsImmediately x)"
  using assms by blast

lemma confirmation_in_goodness_can_follow_a_trial_already_assisted_by_grace:
  fixes probation settled :: "'stage"
    and aided confirmed canFail :: "'stage \<Rightarrow> bool"
  assumes "aided probation \<and> canFail probation"
    "confirmed settled"
    "\<forall> s. confirmed s \<longrightarrow> \<not> canFail s"
  shows "(aided probation \<and> \<not> confirmed probation) \<and> probation \<noteq> settled \<and> \<not> (\<forall> s. aided s \<longrightarrow> confirmed s)"
  using assms by blast

lemma a_distinction_between_sources_of_power_can_hold_when_the_gift_is_present_at_the_same_instant_as_nature:
  fixes first :: "'stage"
    and hasNature hasGift merits :: "'stage \<Rightarrow> bool"
  assumes "hasNature first \<and> hasGift first"
    "\<forall> s. merits s \<longrightarrow> hasGift s"
    "\<forall> s. hasNature s \<longrightarrow> hasGift s \<longrightarrow> merits s"
  shows "merits first \<and> (\<forall> s. hasNature s \<longrightarrow> \<not> hasGift s \<longrightarrow> \<not> merits s) \<and> \<not> (\<forall> s. hasNature s \<longrightarrow> \<not> hasGift s)"
  using assms by blast

lemma an_instantaneous_act_of_consent_can_be_contemporaneous_with_creation_and_still_be_the_act_of_an_existing_subject:
  fixes firstConsent creation :: "nat"
  assumes "creation = 0"
    "firstConsent = creation"
  shows "firstConsent = 0 \<and> \<not> (\<exists> earlier::nat. earlier < firstConsent)"
  using assms by auto

lemma the_meritorious_path_from_grace_to_glory_cannot_be_transferred_to_natural_merit_of_first_grace:
  fixes grace glory :: "'good"
    and earnedByNature earnedByGraciousAct :: "'good \<Rightarrow> bool"
  assumes "\<not> earnedByNature grace"
    "earnedByGraciousAct glory"
  shows "(earnedByGraciousAct glory \<and> \<not> earnedByNature grace) \<and> \<not> (\<forall> x y. earnedByGraciousAct y \<longrightarrow> earnedByNature x)"
  using assms by blast

lemma a_witness_to_grace_before_the_fall_leaves_open_two_timings_until_the_argument_from_original_rectitude_is_added:
  fixes creation later fall :: "nat"
  assumes "creation < later \<and> later < fall"
  shows "(creation < fall \<and> later < fall) \<and> creation \<noteq> later \<and> \<not> (\<forall> t. creation \<le> t \<longrightarrow> t < fall \<longrightarrow> t = creation)"
  using assms by (metis conjunct1 conjunct2 less_imp_le less_irrefl less_trans)

end
