theory AccidentsL
  imports Main
begin

text \<open>DM L.1, paragraphs 5–10. A thing endures insofar as it continues to exist. Suárez allows a
    case of continued existence with no additional feature constituting duration. The same reality
    therefore supports both descriptions, with duration drawing attention to persistence.\<close>
lemma dm_50_1_duration_without_a_superadded_mode:
  fixes sustainedExistence additionalTemporalFeature endures needsSeparateTemporalFeature :: "'bearer \<Rightarrow> bool"
    and x :: "'bearer"
  assumes sustained_existence: "sustainedExistence x \<and> \<not> additionalTemporalFeature x"
    and persistence_suffices: "sustainedExistence x \<longrightarrow> endures x"
    and additional_feature_test: "needsSeparateTemporalFeature x \<longrightarrow> (endures x \<longrightarrow> additionalTemporalFeature x)"
  shows "endures x \<and> \<not> needsSeparateTemporalFeature x"
  using assms by blast

text \<open>DM L.2, paragraphs 3, 10–17. A thing exists at the first instant of its life, but it has
    then had no earlier existence through which to persist. Duration strictly understood requires such
    persistence. A process can satisfy this condition through the continuity of earlier and later parts
    of one change.\<close>
lemma dm_50_2_perseverance_in_existence:
  fixes initialInstant existsAt priorContinuance strictDurationAt continuesFromEarlier :: "'time \<Rightarrow> bool"
    and x :: "'time"
  assumes first_instant: "initialInstant x \<longrightarrow> existsAt x \<and> \<not> priorContinuance x"
    and persistence_requires_past: "strictDurationAt x \<longrightarrow> priorContinuance x"
    and interval_of_existence: "continuesFromEarlier x \<longrightarrow> priorContinuance x \<and> existsAt x"
  shows "(initialInstant x \<longrightarrow> existsAt x \<and> \<not> strictDurationAt x) \<and> (continuesFromEarlier x \<longrightarrow> existsAt x \<and>
        priorContinuance x)"
  using assms by blast

text \<open>DM L.3, paragraphs 6–12. Suárez understands divine eternity as an entire life possessed at
    once, whose existence is necessary, independent and immune to change. Even an incorruptible creature
    depends on continued divine support. Its persistence therefore falls short of eternity in this
    strict sense.\<close>
lemma dm_50_3_eternity_and_necessary_duration:
  fixes strictEternity independent intrinsicallyNecessary cannotChangeUnderAnyPower
        naturallyIndestructibleCreature :: "'being \<Rightarrow> bool"
    and x y :: "'being"
  assumes conditions_of_eternity: "\<forall>z. strictEternity z \<longrightarrow> independent z \<and> intrinsicallyNecessary z"
    and immutability: "intrinsicallyNecessary x \<and> independent x \<longrightarrow> cannotChangeUnderAnyPower x"
    and dependent_creature: "naturallyIndestructibleCreature y \<longrightarrow> \<not> independent y"
  shows "(strictEternity x \<longrightarrow> cannotChangeUnderAnyPower x) \<and> (naturallyIndestructibleCreature y \<longrightarrow> \<not>
        strictEternity y)"
  using assms by blast

text \<open>DM L.4, paragraphs 3–8, 12–15. Comparing God’s duration with a changing world presupposes
    the divine life one is comparing. On Suárez’s account that life is already uniform and free of
    succession. The comparison can describe eternity only because these conditions hold independently of
    it.\<close>
lemma dm_50_4_eternity_without_mental_comparison:
  fixes divineDuration comparedByMind uniformDuration excludesSuccession constitutedByMentalComparison ::
        "'duration \<Rightarrow> bool"
    and d :: "'duration"
  assumes comparison_absent: "divineDuration d \<and> \<not> comparedByMind d"
    and uniform_life: "divineDuration d \<longrightarrow> uniformDuration d \<and> excludesSuccession d"
    and constitutive_comparison_test: "constitutedByMentalComparison d \<longrightarrow> (uniformDuration d \<and>
        excludesSuccession d \<longrightarrow> comparedByMind d)"
  shows "uniformDuration d \<and> excludesSuccession d \<and> \<not> constitutedByMentalComparison d"
  using assms by blast

text \<open>DM L.5, paragraphs 9–14, 18–26. Succession within a thing’s duration requires succession in
    its own existence. An angel’s stable existence can accordingly endure without intrinsic succession.
    Because this existence depends on an external cause, it can still begin or cease.\<close>
lemma dm_50_5_created_permanence:
  fixes stableCreatedBeing changingExistence dependsOnConservation intrinsicTemporalSuccession
        canCeaseThroughExternalCause :: "'being \<Rightarrow> bool"
    and x :: "'being"
  assumes stable_existence: "stableCreatedBeing x \<longrightarrow> \<not> changingExistence x \<and> dependsOnConservation x"
    and succession_requires_change: "intrinsicTemporalSuccession x \<longrightarrow> changingExistence x"
    and dependence_allows_cessation: "dependsOnConservation x \<longrightarrow> canCeaseThroughExternalCause x"
  shows "stableCreatedBeing x \<longrightarrow> \<not> intrinsicTemporalSuccession x \<and> canCeaseThroughExternalCause x"
  using assms by blast

text \<open>DM L.6, paragraphs 5–13, 16–17. Suárez calls the stable duration of a naturally
    incorruptible creature an *aevum*. A corruptible thing can also persist unchanged for a time. An
    incorruptible feature can have stable duration of its own alongside the duration of its bearer.\<close>
lemma dm_50_6_aevum_and_natural_incorruptibility:
  fixes stableDurationOfIncorruptibleCreature stableCreatedExistence naturallyIncorruptible
        naturallyCorruptible naturallyIndestructibleFeature :: "'a \<Rightarrow> bool"
    and x y :: "'a"
  assumes permanence_criterion: "\<forall>z. stableDurationOfIncorruptibleCreature z \<longleftrightarrow> stableCreatedExistence z \<and>
        naturallyIncorruptible z"
    and natural_corruptibility: "naturallyCorruptible x \<longrightarrow> \<not> naturallyIncorruptible x"
    and incorruptible_feature: "naturallyIndestructibleFeature y \<longrightarrow> stableCreatedExistence y \<and>
        naturallyIncorruptible y"
  shows "(naturallyCorruptible x \<longrightarrow> \<not> stableDurationOfIncorruptibleCreature x) \<and>
        (naturallyIndestructibleFeature y \<longrightarrow> stableDurationOfIncorruptibleCreature y)"
  using assms by blast

text \<open>DM L.7, paragraphs 2–10. A corruptible object can remain intrinsically unchanged while
    changes elsewhere measure how long it exists. Its capacity to cease existing gives no reason to
    posit continuous intrinsic change. That same capacity distinguishes its duration from the natural
    permanence of an incorruptible creature.\<close>
lemma dm_50_7_duration_of_a_corruptible:
  fixes stableButDestructible stableExistence canCorruptNaturally permanentDuration
        stableDurationOfIncorruptibleCreature :: "'a \<Rightarrow> bool"
    and x :: "'a"
  assumes corruptible_bearer: "stableButDestructible x \<longrightarrow> stableExistence x \<and> canCorruptNaturally x"
    and persistence_suffices: "stableExistence x \<longrightarrow> permanentDuration x"
    and incorruptibility_requirement: "stableDurationOfIncorruptibleCreature x \<longrightarrow> \<not> canCorruptNaturally x"
  shows "stableButDestructible x \<longrightarrow> permanentDuration x \<and> \<not> stableDurationOfIncorruptibleCreature x"
  using assms by blast

text \<open>DM L.8, paragraphs 2–7. A genuinely continuous process has a successive duration of its own.
    Suárez also allows that a finite spirit could undergo a continuous change. If so, the succession in
    that spirit is sufficient for intrinsic time even without a moving body.\<close>
lemma dm_50_8_time_of_successive_being:
  fixes successiveInSpirit continuousChange hasBodilyBearer successiveDuration intrinsicTime :: "'change \<Rightarrow>
        bool"
    and m :: "'change"
  assumes spiritual_change: "successiveInSpirit m \<longrightarrow> continuousChange m \<and> \<not> hasBodilyBearer m"
    and successive_existence: "continuousChange m \<longrightarrow> successiveDuration m"
    and duration_of_change: "successiveDuration m \<longrightarrow> intrinsicTime m"
  shows "successiveInSpirit m \<longrightarrow> intrinsicTime m \<and> \<not> hasBodilyBearer m"
  using assms by blast

text \<open>DM L.9, paragraphs 1–9, 14–16, 20–26. The intrinsic time of a process is the duration of
    that very process. Considering the process as continuing gives a different account of the same
    reality. Its continuity precludes analysis as a sequence made up solely of discrete instants.\<close>
lemma dm_50_9_intrinsic_time_of_motion:
  fixes continuousFlow discreteSeriesOfInstants :: "'a \<Rightarrow> bool"
    and timeOf intrinsicDurationOf oneAndTheSameProcess differentDescriptions :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and t m :: "'a"
  assumes time_of_process: "timeOf t m \<longrightarrow> intrinsicDurationOf t m"
    and one_process: "intrinsicDurationOf t m \<longrightarrow> oneAndTheSameProcess t m"
    and different_descriptions: "timeOf t m \<longrightarrow> differentDescriptions t m"
    and continuity_condition: "continuousFlow t \<longrightarrow> \<not> discreteSeriesOfInstants t"
  shows "(timeOf t m \<longrightarrow> oneAndTheSameProcess t m \<and> differentDescriptions t m) \<and> (continuousFlow t \<longrightarrow> \<not>
        discreteSeriesOfInstants t)"
  using assms by blast

text \<open>DM L.10, paragraphs 2–3, 8–12. Every motion has its own duration. A motion serves as a
    common clock only if it is suitable for comparison and adopted as a standard. In Suárez’s cosmology
    celestial motion plays this role. Its regularity helps explain its suitability.\<close>
lemma dm_50_10_a_common_clock:
  fixes intrinsicMotion hasOwnDuration commonStandard suitableAsClock adopted :: "'motion \<Rightarrow> bool"
    and m sky :: "'motion"
  assumes duration_of_change: "intrinsicMotion m \<longrightarrow> hasOwnDuration m"
    and standard_criterion: "\<forall>z. commonStandard z \<longleftrightarrow> suitableAsClock z \<and> adopted z"
    and standard_adopted: "suitableAsClock sky \<and> adopted sky"
  shows "commonStandard sky \<and> (intrinsicMotion m \<and> \<not> adopted m \<longrightarrow> hasOwnDuration m \<and> \<not> commonStandard m)"
  using assms by blast

text \<open>DM L.11, paragraphs 1–2, 6–13. A common clock tells us how long a physical change takes.
    Determining speed also requires distance. Equal elapsed times can contain different numbers of acts,
    and Suárez gives no reason to make the clock the means by which an angel knows its own persistence.\<close>
lemma dm_50_11_what_a_clock_measures:
  fixes physicalMotion measurableDuration speedKnownFromComparison spatialMagnitudeKnown :: "'a \<Rightarrow> bool"
    and sameElapsed sameNumberOfActs durationDeterminesCount :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and m a b :: "'a"
  assumes timed_motion: "physicalMotion m \<longrightarrow> measurableDuration m"
    and speed_requires_distance: "speedKnownFromComparison m \<longrightarrow> spatialMagnitudeKnown m"
    and equal_elapsed_unequal_counts: "sameElapsed a b \<and> \<not> sameNumberOfActs a b"
    and count_determination_test: "durationDeterminesCount a b \<longrightarrow> (sameElapsed a b \<longrightarrow> sameNumberOfActs a b)"
  shows "(physicalMotion m \<and> \<not> spatialMagnitudeKnown m \<longrightarrow> measurableDuration m \<and> \<not> speedKnownFromComparison m)
        \<and> \<not> durationDeterminesCount a b"
  using assms by blast

text \<open>DM L.12, paragraphs 14–16, 21–25. Both stable and successive created durations ground true
    claims about when something exists. The temporal description can differ in sense even where duration
    adds no separate entity. God’s uncreated duration belongs to his essence and falls outside the
    category.\<close>
lemma dm_50_12_extension_of_when:
  fixes createdDuration supportsTemporalPredication fallsInTemporalCategory finiteDuration uncreatedEternity
        :: "'a \<Rightarrow> bool"
    and d e :: "'a"
  assumes time_of_creature: "createdDuration d \<longrightarrow> supportsTemporalPredication d"
    and time_predication: "supportsTemporalPredication d \<longrightarrow> fallsInTemporalCategory d"
    and finitude_condition: "fallsInTemporalCategory e \<longrightarrow> finiteDuration e"
    and uncreated_eternity: "uncreatedEternity e \<longrightarrow> \<not> finiteDuration e"
  shows "(createdDuration d \<longrightarrow> fallsInTemporalCategory d) \<and> (uncreatedEternity e \<longrightarrow> \<not> fallsInTemporalCategory
        e)"
  using assms by blast

end
