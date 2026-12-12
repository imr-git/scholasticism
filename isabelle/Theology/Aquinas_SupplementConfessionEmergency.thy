theory Aquinas_SupplementConfessionEmergency
  imports Aquinas_SupplementConfessionJurisdiction
begin

lemma absence_of_ordinary_jurisdiction_excludes_absolution_only_if_emergency_authorization_is_excluded:
  fixes priest :: "'e"
    and ordinaryJurisdiction mayAbsolveDying :: "'e \<Rightarrow> bool"
  assumes "\<not> ordinaryJurisdiction priest"
      "(\<forall> x. mayAbsolveDying x \<longrightarrow> ordinaryJurisdiction x)"
  shows "\<not> mayAbsolveDying priest"
  using assms by blast

lemma return_to_the_parish_priest_would_imply_incomplete_absolution_only_if_the_only_reason_were_a_new_absolution:
  fixes survivor :: "'e"
    and mustReturn fullyAbsolved :: "'e \<Rightarrow> bool"
  assumes "mustReturn survivor"
      "(\<forall> x. mustReturn x \<longrightarrow> \<not> fullyAbsolved x)"
  shows "\<not> fullyAbsolved survivor"
  using assms by blast

lemma the_baptismal_parity_of_a_lay_and_an_outside_minister_cannot_decide_absolution_without_parity_for_penance:
  fixes lay outsider :: "'e"
    and mayBaptize mayAbsolve :: "'e \<Rightarrow> bool"
  assumes "mayBaptize lay"
      "mayBaptize outsider"
      "\<not> mayAbsolve lay"
      "(\<forall> x y. mayBaptize x \<longrightarrow> mayBaptize y \<longrightarrow> (mayAbsolve x \<longleftrightarrow> mayAbsolve y))"
  shows "\<not> mayAbsolve outsider"
  using assms by blast

lemma the_argument_from_bodily_necessity_requires_an_analogy_to_emergency_spiritual_access:
  fixes dying :: "'e"
    and extremeNeed accessOutsideOrdinaryClaim mayApproachOtherPriest :: "'e \<Rightarrow> bool"
  assumes "extremeNeed dying"
      "(\<forall> x. extremeNeed x \<longrightarrow> accessOutsideOrdinaryClaim x)"
      "(\<forall> x. accessOutsideOrdinaryClaim x \<longrightarrow> extremeNeed x \<longrightarrow> mayApproachOtherPriest x)"
  shows "mayApproachOtherPriest dying"
  using assms by blast

lemma the_emergency_authority_cited_in_the_sentences_applies_where_the_bishop_is_absent_and_extreme_necessity_urges:
  fixes caseAtDeath :: "'e"
    and bishopAbsent extremeNecessity mayReconcile :: "'e \<Rightarrow> bool"
  assumes "bishopAbsent caseAtDeath"
      "extremeNecessity caseAtDeath"
      "(\<forall> x. bishopAbsent x \<longrightarrow> extremeNecessity x \<longrightarrow> mayReconcile x)"
  shows "mayReconcile caseAtDeath"
  using assms by blast

lemma authorized_exercise_is_compatible_with_lack_of_an_ordinary_jurisdictional_title:
  fixes priest :: "'e"
    and ordinaryTitle emergencyCommission mayExercise :: "'e \<Rightarrow> bool"
  assumes "\<not> ordinaryTitle priest"
      "emergencyCommission priest"
      "(\<forall> x. emergencyCommission x \<longrightarrow> mayExercise x)"
  shows "mayExercise priest \<and> \<not> ordinaryTitle priest"
  using assms by blast

lemma giving_notice_to_the_ordinary_does_not_require_a_second_absolution_of_the_same_fault:
  fixes survivor :: "'e"
    and shouldGiveNotice alreadyAbsolved needsSameAbsolution :: "'e \<Rightarrow> bool"
  assumes "shouldGiveNotice survivor"
      "alreadyAbsolved survivor"
      "(\<forall> x. alreadyAbsolved x \<longrightarrow> \<not> needsSameAbsolution x)"
  shows "shouldGiveNotice survivor \<and> \<not> needsSameAbsolution survivor"
  using assms by blast

lemma the_difference_between_the_sanctified_element_and_the_sanctified_minister_breaks_the_analogy:
  fixes lay :: "'e"
    and mayBaptize priestlyCharacter mayAbsolveInPenance :: "'e \<Rightarrow> bool"
  assumes "mayBaptize lay"
      "\<not> priestlyCharacter lay"
      "(\<forall> x. mayAbsolveInPenance x \<longrightarrow> priestlyCharacter x)"
  shows "mayBaptize lay \<and> \<not> mayAbsolveInPenance lay"
  using assms by blast

lemma if_severity_tracked_pleasure_alone_it_could_rank_a_lesser_fault_more_severely:
  fixes lesser greater :: "'e"
    and pleasure guilt penalty :: "'e \<Rightarrow> nat"
  assumes "guilt lesser < guilt greater"
      "pleasure greater < pleasure lesser"
      "(\<forall> x y. pleasure x < pleasure y \<longrightarrow> penalty x < penalty y)"
  shows "guilt lesser < guilt greater \<and> penalty greater < penalty lesser"
  using assms by blast

lemma identical_moral_obligation_and_unequal_penalties_would_refute_one_unqualified_measure:
  fixes old newOrder :: "'e"
    and moralDuty assignedPenalty :: "'e \<Rightarrow> nat"
  assumes "moralDuty old = moralDuty newOrder"
      "assignedPenalty old \<noteq> assignedPenalty newOrder"
  shows "\<not> ((\<forall> x y. moralDuty x = moralDuty y \<longrightarrow> assignedPenalty x = assignedPenalty y))"
  using assms by blast

lemma the_seven_and_ten_year_tariffs_reverse_the_guilt_order_assumed_by_the_objection:
  fixes layDeed clericalDeed :: "'e"
    and gravity termYears :: "'e \<Rightarrow> nat"
  assumes "gravity clericalDeed < gravity layDeed"
      "termYears layDeed = 7"
      "termYears clericalDeed = 10"
  shows "\<not> ((\<forall> x y. gravity x < gravity y \<longrightarrow> termYears x \<le> termYears y))"
proof
  assume ordered: "\<forall>x y. gravity x < gravity y \<longrightarrow> termYears x \<le> termYears y"
  from ordered assms(1) have "termYears clericalDeed \<le> termYears layDeed" by blast
  with assms(2,3) show False by simp
qed

lemma a_shorter_tariff_for_a_sacral_accident_would_reverse_an_order_based_solely_on_the_object_offended:
  fixes spill other :: "'e"
    and objectGravity penalty :: "'e \<Rightarrow> nat"
  assumes "objectGravity other < objectGravity spill"
      "penalty spill < penalty other"
  shows "\<not> ((\<forall> x y. objectGravity x < objectGravity y \<longrightarrow> penalty x \<le> penalty y))"
  using assms by (metis not_less)

lemma an_interpretation_of_measure_to_measure_yields_proportionality_for_the_debt_assessed:
  fixes lesser greater :: "'e"
    and faultMeasure debtMeasure :: "'e \<Rightarrow> nat"
  assumes "faultMeasure lesser < faultMeasure greater"
      "(\<forall> x y. faultMeasure x < faultMeasure y \<longrightarrow> debtMeasure x < debtMeasure y)"
  shows "debtMeasure lesser < debtMeasure greater"
  using assms by blast

lemma restoration_of_equality_requires_a_payment_corresponding_to_the_debt:
  fixes debt paid :: "nat"
  assumes "debt \<le> paid"
      "paid \<le> debt"
  shows "paid = debt"
  using assms by auto

lemma lesser_pleasure_does_not_exclude_greater_self_exaltation_in_a_graver_fault:
  fixes first second :: "'e"
    and pleasure selfExaltation :: "'e \<Rightarrow> nat"
  assumes "pleasure first < pleasure second"
      "selfExaltation second < selfExaltation first"
  shows "\<not> ((\<forall> x y. pleasure x < pleasure y \<longrightarrow> selfExaltation x \<le> selfExaltation y))"
  using assms by (metis not_less)

lemma release_from_ritual_irregularity_does_not_entail_release_from_every_penal_debt:
  fixes person :: "'e"
    and freedFromIrregularity stillOwesDebt :: "'e \<Rightarrow> bool"
  assumes "freedFromIrregularity person"
      "stillOwesDebt person"
  shows "\<not> ((\<forall> x. freedFromIrregularity x \<longrightarrow> \<not> stillOwesDebt x))"
  using assms by blast

lemma a_precautionary_tariff_can_exceed_the_underlying_debt_without_increasing_that_debt:
  fixes assessedDebt remedialTariff :: "nat"
  assumes "assessedDebt < remedialTariff"
  shows "remedialTariff \<noteq> assessedDebt"
  using assms by auto

lemma different_intentions_can_change_the_comparison_while_the_physical_event_is_the_same_kind:
  fixes accident deliberate :: "'e"
    and eventKind :: "'e \<Rightarrow> 'f"
    and voluntary :: "'e \<Rightarrow> bool"
  assumes "eventKind accident = eventKind deliberate"
      "\<not> voluntary accident"
      "voluntary deliberate"
  shows "eventKind accident = eventKind deliberate \<and> accident \<noteq> deliberate"
  using assms by metis

end
