theory Acting_For_The_Church_And_Retaining_Orders
  imports Ministerial_Fault_And_The_Different_Efficacies_Of_Prayer
begin

lemma the_inference_from_leos_denial_of_true_sacrifice_outside_the_church_depends_on_what_the_word_true_qualifies:
  fixes priest :: "'p"
    and inCommunion trueSacrifice effects :: "'p \<Rightarrow> bool"
  assumes "\<not> inCommunion priest"
    "\<forall> p. trueSacrifice p \<longrightarrow> inCommunion p"
    "\<forall> p. effects p \<longrightarrow> trueSacrifice p"
  shows "\<not> effects priest"
  using assms by blast

lemma the_difference_between_sacramental_reception_and_its_spiritual_fruit_supplies_two_senses_of_true_sacrifice:
  fixes priest :: "'p"
    and sacramental fruitful rightlyOffered :: "'p \<Rightarrow> bool"
  assumes "sacramental priest"
    "\<not> rightlyOffered priest"
    "\<forall> p. fruitful p \<longrightarrow> rightlyOffered p"
  shows "(sacramental priest \<and> \<not> fruitful priest) \<and> \<not> (\<forall> p. sacramental p \<longrightarrow> fruitful p)"
  by (rule augustines_condition_of_formed_faith_restricts_spiritual_eating_without_excluding_every_sacramental_reception[where person=priest and outward=sacramental and spiritual=fruitful and formed=rightlyOffered, OF assms(1-3)])

lemma refusing_to_admit_a_returning_cleric_in_priestly_dignity_entails_his_incapacity_only_if_every_effective_minister_is_so_admitted:
  fixes cleric :: "'p"
    and admittedWithDignity consecrates :: "'p \<Rightarrow> bool"
  assumes "\<not> admittedWithDignity cleric"
    "\<forall> p. consecrates p \<longrightarrow> admittedWithDignity p"
  shows "\<not> consecrates cleric"
  using assms by blast

lemma the_permission_to_baptize_in_necessity_supplies_an_exception_in_exercise_with_no_corresponding_permission_to_celebrate:
  fixes priest :: "'p"
    and separated necessity mayBaptize mayCelebrate :: "'p \<Rightarrow> bool"
  assumes "separated priest"
    "necessity priest"
    "\<forall> p. separated p \<longrightarrow> necessity p \<longrightarrow> mayBaptize p"
    "\<forall> p. separated p \<longrightarrow> \<not> mayCelebrate p"
  shows "(mayBaptize priest \<and> \<not> mayCelebrate priest) \<and> \<not> (\<forall> p. mayBaptize p \<longrightarrow> mayCelebrate p)"
  using assms by blast

lemma the_plural_offering_argument_reaches_the_eucharist_only_by_making_ecclesial_representation_necessary_to_consecration:
  fixes attempt baptism :: "'a"
    and canOffer speaksForChurch outside otherValid :: "'a \<Rightarrow> bool"
  assumes "outside attempt"
    "\<forall> a. canOffer a \<longrightarrow> speaksForChurch a"
    "\<forall> a. outside a \<longrightarrow> \<not> speaksForChurch a"
    "outside baptism"
    "otherValid baptism"
  shows "\<not> canOffer attempt \<and> \<not> (\<forall> a. outside a \<longrightarrow> \<not> otherValid a)"
  by (rule the_plural_offering_restricts_a_severed_minister_only_on_the_premise_of_acting_in_the_person_of_the_church[where attempt=attempt and other=baptism and canOffer=canOffer and speaksForChurch=speaksForChurch and outside=outside and validOther=otherValid, OF assms(1-5)])

lemma orders_can_ground_the_consecration_while_separation_deprives_the_public_petition_of_its_ecclesial_ground:
  fixes priest :: "'p"
    and ordered united representsChrist consecrates publicPrayerEffective :: "'p \<Rightarrow> bool"
  assumes "ordered priest"
    "\<not> united priest"
    "\<forall> p. ordered p \<longrightarrow> representsChrist p"
    "\<forall> p. representsChrist p \<longrightarrow> consecrates p"
    "\<forall> p. publicPrayerEffective p \<longrightarrow> united p"
  shows "consecrates priest \<and> \<not> publicPrayerEffective priest"
  using assms by blast

lemma the_intact_ordination_of_a_reconciled_minister_supports_capacity_even_when_the_exercise_of_his_former_office_is_withheld:
  fixes returning :: "'p"
    and retained exercise repeatOrders consecratesValidly :: "'p \<Rightarrow> bool"
  assumes "retained returning"
    "\<not> exercise returning"
    "\<forall> p. retained p \<longrightarrow> \<not> repeatOrders p"
    "\<forall> p. retained p \<longrightarrow> consecratesValidly p"
  shows "(consecratesValidly returning \<and> \<not> repeatOrders returning) \<and> \<not> (\<forall> p. retained p \<longrightarrow> exercise p)"
proof -
  have h: "\<not> repeatOrders returning \<and> \<not> (\<forall>p. retained p \<longrightarrow> exercise p)" by (rule retained_ordination_is_compatible_with_being_denied_the_exercise_of_an_office_after_return[where returning=returning and remainsOrdained=retained and mayExercise=exercise and needsReordination=repeatOrders, OF assms(1-3)])
  from h assms(1,4) show ?thesis by blast
qed

lemma those_ordained_before_and_after_separation_can_share_a_power_and_its_unlawful_exercise_while_differing_in_the_manner_of_acquisition:
  fixes earlier later :: "'p"
    and ordered separated receivedRightly permitted retainsPower :: "'p \<Rightarrow> bool"
  assumes "ordered earlier \<and> ordered later"
    "separated earlier \<and> separated later"
    "receivedRightly earlier \<and> \<not> receivedRightly later"
    "\<forall> p. ordered p \<longrightarrow> retainsPower p"
    "\<forall> p. separated p \<longrightarrow> \<not> permitted p"
  shows "(retainsPower earlier \<and> \<not> permitted earlier) \<and> (retainsPower later \<and> \<not> permitted later) \<and> earlier \<noteq> later"
proof -
  have a: "retainsPower earlier \<and> \<not> permitted earlier" by (rule loss_of_communion_can_remove_permission_while_leaving_a_sacramental_power[where minister=earlier and receivedOrders=ordered and separated=separated and mayExercise=permitted and retainsPower=retainsPower], use assms in auto)
  have b: "retainsPower later \<and> \<not> permitted later" by (rule loss_of_communion_can_remove_permission_while_leaving_a_sacramental_power[where minister=later and receivedOrders=ordered and separated=separated and mayExercise=permitted and retainsPower=retainsPower], use assms in auto)
  from a b assms(3) show ?thesis by auto
qed

lemma an_asserted_loss_of_power_would_exclude_the_degraded_priest_from_consecrating_without_excluding_his_baptizing:
  fixes priest :: "'p"
    and power consecrates baptizes :: "'p \<Rightarrow> bool"
  assumes "\<not> power priest \<and> baptizes priest"
    "\<forall> p. consecrates p \<longrightarrow> power p"
  shows "\<not> consecrates priest \<and> baptizes priest"
  using assms by blast

lemma the_canonical_question_is_compatible_with_opposite_answers_until_an_answer_is_supplied:
  fixes first second :: "'r"
    and asks affirmsLoss :: "'r \<Rightarrow> bool"
  assumes "asks first \<and> asks second"
    "affirmsLoss first \<and> \<not> affirmsLoss second"
  shows "\<not> (\<forall> r. asks r \<longrightarrow> affirmsLoss r) \<and> \<not> (\<forall> r. asks r \<longrightarrow> \<not> affirmsLoss r)"
  using assms by blast

lemma the_inference_from_bishop_as_giver_to_bishop_as_remover_needs_a_rule_covering_an_instrumental_giver:
  fixes bishop :: "'p"
    and ordains administersGift canRevoke :: "'p \<Rightarrow> bool"
  assumes "ordains bishop"
    "\<forall> p. ordains p \<longrightarrow> administersGift p"
    "\<forall> p. administersGift p \<longrightarrow> canRevoke p"
  shows "canRevoke bishop"
  using assms by blast

lemma the_bishop_as_instrument_in_conferring_orders_need_not_be_able_to_revoke_what_he_confers:
  fixes bishop :: "'p"
    and confersAsInstrument principal canRevoke :: "'p \<Rightarrow> bool"
  assumes "confersAsInstrument bishop"
    "\<not> principal bishop"
    "\<forall> p. canRevoke p \<longrightarrow> principal p"
  shows "(confersAsInstrument bishop \<and> \<not> canRevoke bishop) \<and> \<not> (\<forall> p. confersAsInstrument p \<longrightarrow> canRevoke p)"
  using assms by blast

lemma the_objection_concludes_loss_of_power_by_excluding_the_alternative_that_degradation_removes_only_its_exercise:
  fixes priest :: "'p"
    and losesPower onlyExercise samePenalty :: "'p \<Rightarrow> bool"
  assumes "losesPower priest \<or> onlyExercise priest"
    "\<forall> p. onlyExercise p \<longrightarrow> samePenalty p"
    "\<not> samePenalty priest"
  shows "losesPower priest"
  using assms by blast

lemma the_duration_assigned_to_the_loss_of_exercise_distinguishes_two_censures_even_when_both_withhold_exercise_now:
  fixes excommunication degradation :: "'c"
    and withholdsNow temporary :: "'c \<Rightarrow> bool"
  assumes "withholdsNow excommunication \<and> withholdsNow degradation"
    "temporary excommunication"
    "\<not> temporary degradation"
  shows "(withholdsNow excommunication \<and> withholdsNow degradation) \<and> excommunication \<noteq> degradation"
  using assms by metis

lemma the_analogy_of_reconciliation_without_repetition_yields_a_preserved_character_in_both_baptism_and_orders:
  fixes baptism order :: "'r"
    and repeated lost :: "'r \<Rightarrow> bool"
  assumes "\<not> repeated baptism \<and> \<not> repeated order"
    "\<forall> r. lost r \<longrightarrow> repeated r"
  shows "\<not> lost baptism \<and> \<not> lost order"
  using assms by blast

lemma the_permanence_of_priestly_character_carries_its_consecrating_power_through_degradation:
  fixes mark :: "'e"
    and fromPriesthood subjectPersists indelible powerRemains mayExercise :: "'e \<Rightarrow> bool"
  assumes "fromPriesthood mark"
    "subjectPersists mark"
    "\<forall> x. fromPriesthood x \<longrightarrow> subjectPersists x \<longrightarrow> indelible x"
    "\<forall> x. indelible x \<longrightarrow> powerRemains x"
    "\<not> mayExercise mark"
  shows "(indelible mark \<and> powerRemains mark) \<and> \<not> mayExercise mark"
proof -
  have kept: "indelible mark" by (rule a_permanent_priesthood_and_an_incorruptible_subject_ground_indelibility[where mark=mark and derivesFromEternalPriesthood=fromPriesthood and subjectPersists=subjectPersists and indelible=indelible, OF assms(1-3)])
  from kept assms(4,5) show ?thesis by blast
qed

end
