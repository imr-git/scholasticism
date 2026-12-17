theory AccidentsXLV
  imports Main
begin

text \<open>DM XLV.1, paragraphs 2–10. Suárez distinguishes four kinds of opposition. Correlative and
    contrary pairs have positive terms. A privation concerns a missing feature in a bearer suited to
    have it. A contradictory denial requires no such suitability.\<close>
lemma dm_45_1_division_of_opposition:
  fixes opposed positivePair negativeExtreme correlative contrary oppositionByAbsence contradictory ::
        "'extreme \<Rightarrow> 'extreme \<Rightarrow> bool"
    and a b :: "'extreme"
  assumes positive_or_negative: "opposed a b \<longrightarrow> positivePair a b \<or> negativeExtreme a b"
    and positive_cases: "positivePair a b \<longrightarrow> correlative a b \<or> contrary a b"
    and negative_cases: "negativeExtreme a b \<longrightarrow> oppositionByAbsence a b \<or> contradictory a b"
  shows "opposed a b \<longrightarrow> (correlative a b \<or> contrary a b) \<or> oppositionByAbsence a b \<or> contradictory a b"
  using assms by blast

text \<open>DM XLV.2, paragraphs 4–10, 14–20. Strict contraries are positive extremes within one kind.
    They exclude one another from the same suitable bearer at their full strength. Mere difference, the
    absence of a feature and the converse descriptions of a relation each fail to meet the full set of
    conditions.\<close>
lemma dm_45_2_strict_contrariety:
  fixes strictContraries positiveExtremes maximallyDistant mutuallyExpel mereCorrelatives privativePair ::
        "'extreme \<Rightarrow> 'extreme \<Rightarrow> bool"
    and a b :: "'extreme"
  assumes requirements_for_contraries: "strictContraries a b \<longrightarrow> positiveExtremes a b \<and> maximallyDistant a b \<and>
        mutuallyExpel a b"
    and correlatives_can_coexist: "mereCorrelatives a b \<longrightarrow> \<not> mutuallyExpel a b"
    and privation_is_absence: "privativePair a b \<longrightarrow> \<not> positiveExtremes a b"
  shows "(mereCorrelatives a b \<or> privativePair a b) \<longrightarrow> \<not> strictContraries a b"
  using assms by blast

text \<open>DM XLV.3, paragraphs 2–8. Some qualities have no contrary. Where changes such as heating and
    cooling count as contraries, their opposition derives from the qualities toward which they tend. The
    direction of explanation runs from the outcomes to the processes.\<close>
lemma dm_45_3_root_of_contrariety:
  fixes dispositionToAcceptFirstPrinciples quality hasContrary :: "'a \<Rightarrow> bool"
    and contraryChanges opposedOutcomes oppositionGroundedInQualities :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b h :: "'a"
  assumes opposition_of_results: "contraryChanges a b \<longrightarrow> opposedOutcomes a b"
    and qualitative_basis: "opposedOutcomes a b \<longrightarrow> oppositionGroundedInQualities a b"
    and disposition_without_contrary: "dispositionToAcceptFirstPrinciples h \<longrightarrow> quality h \<and> \<not> hasContrary h"
  shows "(contraryChanges a b \<longrightarrow> oppositionGroundedInQualities a b) \<and> (dispositionToAcceptFirstPrinciples h \<longrightarrow>
        quality h \<and> \<not> hasContrary h)"
  using assms by blast

text \<open>DM XLV.4, paragraphs 3–8, 13–16. During a natural change, opposed qualities can coexist at
    partial strength. Their natural tendency to displace one another prevents both from being present at
    maximum strength. Suárez allows that divine power could suspend that tendency and distinguishes this
    possibility from a logical contradiction.\<close>
lemma dm_45_4_degrees_of_contraries:
  fixes mixedDuringChange hasOpposedDegrees naturallyMixed bothAtMaximum formalContradiction
        possibleByDivinePower naturalExclusionSuspended coexistingFullDegrees :: "'situation \<Rightarrow> bool"
    and s w :: "'situation"
  assumes partial_mixture: "mixedDuringChange s \<longrightarrow> hasOpposedDegrees s"
    and natural_limit: "hasOpposedDegrees s \<and> naturallyMixed s \<longrightarrow> \<not> bothAtMaximum s"
    and changing_subject: "mixedDuringChange s \<and> naturallyMixed s"
    and contradiction_is_impossible: "formalContradiction w \<longrightarrow> \<not> possibleByDivinePower w"
    and suspension_possible: "naturalExclusionSuspended w \<longrightarrow> possibleByDivinePower w"
    and full_strength_under_suspension: "naturalExclusionSuspended w \<longrightarrow> coexistingFullDegrees w"
  shows "(hasOpposedDegrees s \<and> \<not> bothAtMaximum s) \<and> (naturalExclusionSuspended w \<longrightarrow> coexistingFullDegrees w \<and>
        \<not> formalContradiction w)"
  using assms by blast

end
