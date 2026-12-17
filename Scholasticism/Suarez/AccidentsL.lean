import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM L.1 §§5–10. A thing endures insofar as it continues to exist. Suárez allows a case of continued
    existence with no additional feature constituting duration. The same reality therefore supports both
    descriptions, with duration drawing attention to persistence. -/
theorem dm_50_1_duration_without_a_superadded_mode {Bearer : Type u}
    (sustainedExistence additionalTemporalFeature endures needsSeparateTemporalFeature : Bearer → Prop)
    (x : Bearer)
    (sustained_existence : sustainedExistence x ∧ ¬ additionalTemporalFeature x)
    (persistence_suffices : sustainedExistence x → endures x)
    (additional_feature_test : needsSeparateTemporalFeature x → (endures x → additionalTemporalFeature x))
    : endures x ∧ ¬ needsSeparateTemporalFeature x := by
  classical
  aesop

/-- DM L.2 §§3, 10–17. A thing exists at the first instant of its life, but it has then had no earlier
    existence through which to persist. Duration strictly understood requires such persistence. A
    process can satisfy this condition through the continuity of earlier and later parts of one change. -/
theorem dm_50_2_perseverance_in_existence {Time : Type u}
    (initialInstant existsAt priorContinuance strictDurationAt continuesFromEarlier : Time → Prop)
    (x : Time)
    (first_instant : initialInstant x → existsAt x ∧ ¬ priorContinuance x)
    (persistence_requires_past : strictDurationAt x → priorContinuance x)
    (interval_of_existence : continuesFromEarlier x → priorContinuance x ∧ existsAt x)
    : (initialInstant x → existsAt x ∧ ¬ strictDurationAt x) ∧ (continuesFromEarlier x → existsAt x ∧
        priorContinuance x) := by
  classical
  aesop

/-- DM L.3 §§6–12. Suárez understands divine eternity as an entire life possessed at once, whose
    existence is necessary, independent and immune to change. Even an incorruptible creature depends on
    continued divine support. Its persistence therefore falls short of eternity in this strict sense. -/
theorem dm_50_3_eternity_and_necessary_duration {Being : Type u}
    (strictEternity independent intrinsicallyNecessary cannotChangeUnderAnyPower
        naturallyIndestructibleCreature : Being → Prop)
    (x y : Being)
    (conditions_of_eternity : ∀ z, strictEternity z → independent z ∧ intrinsicallyNecessary z)
    (immutability : intrinsicallyNecessary x ∧ independent x → cannotChangeUnderAnyPower x)
    (dependent_creature : naturallyIndestructibleCreature y → ¬ independent y)
    : (strictEternity x → cannotChangeUnderAnyPower x) ∧ (naturallyIndestructibleCreature y → ¬
        strictEternity y) := by
  classical
  aesop

/-- DM L.4 §§3–8, 12–15. Comparing God’s duration with a changing world presupposes the divine life one
    is comparing. On Suárez’s account that life is already uniform and free of succession. The
    comparison can describe eternity only because these conditions hold independently of it. -/
theorem dm_50_4_eternity_without_mental_comparison {Duration : Type u}
    (divineDuration comparedByMind uniformDuration excludesSuccession constitutedByMentalComparison :
        Duration → Prop)
    (d : Duration)
    (comparison_absent : divineDuration d ∧ ¬ comparedByMind d)
    (uniform_life : divineDuration d → uniformDuration d ∧ excludesSuccession d)
    (constitutive_comparison_test : constitutedByMentalComparison d → (uniformDuration d ∧ excludesSuccession
        d → comparedByMind d))
    : uniformDuration d ∧ excludesSuccession d ∧ ¬ constitutedByMentalComparison d := by
  classical
  aesop

/-- DM L.5 §§9–14, 18–26. Succession within a thing’s duration requires succession in its own existence.
    An angel’s stable existence can accordingly endure without intrinsic succession. Because this
    existence depends on an external cause, it can still begin or cease. -/
theorem dm_50_5_created_permanence {Being : Type u}
    (stableCreatedBeing changingExistence dependsOnConservation intrinsicTemporalSuccession
        canCeaseThroughExternalCause : Being → Prop)
    (x : Being)
    (stable_existence : stableCreatedBeing x → ¬ changingExistence x ∧ dependsOnConservation x)
    (succession_requires_change : intrinsicTemporalSuccession x → changingExistence x)
    (dependence_allows_cessation : dependsOnConservation x → canCeaseThroughExternalCause x)
    : stableCreatedBeing x → ¬ intrinsicTemporalSuccession x ∧ canCeaseThroughExternalCause x := by
  classical
  aesop

/-- DM L.6 §§5–13, 16–17. Suárez calls the stable duration of a naturally incorruptible creature an
    *aevum*. A corruptible thing can also persist unchanged for a time. An incorruptible feature can
    have stable duration of its own alongside the duration of its bearer. -/
theorem dm_50_6_aevum_and_natural_incorruptibility {Entity : Type u}
    (stableDurationOfIncorruptibleCreature stableCreatedExistence naturallyIncorruptible naturallyCorruptible
        naturallyIndestructibleFeature : Entity → Prop)
    (x y : Entity)
    (permanence_criterion : ∀ z, stableDurationOfIncorruptibleCreature z ↔ stableCreatedExistence z ∧
        naturallyIncorruptible z)
    (natural_corruptibility : naturallyCorruptible x → ¬ naturallyIncorruptible x)
    (incorruptible_feature : naturallyIndestructibleFeature y → stableCreatedExistence y ∧
        naturallyIncorruptible y)
    : (naturallyCorruptible x → ¬ stableDurationOfIncorruptibleCreature x) ∧ (naturallyIndestructibleFeature
        y → stableDurationOfIncorruptibleCreature y) := by
  classical
  aesop

/-- DM L.7 §§2–10. A corruptible object can remain intrinsically unchanged while changes elsewhere
    measure how long it exists. Its capacity to cease existing gives no reason to posit continuous
    intrinsic change. That same capacity distinguishes its duration from the natural permanence of an
    incorruptible creature. -/
theorem dm_50_7_duration_of_a_corruptible {Entity : Type u}
    (stableButDestructible stableExistence canCorruptNaturally permanentDuration
        stableDurationOfIncorruptibleCreature : Entity → Prop)
    (x : Entity)
    (corruptible_bearer : stableButDestructible x → stableExistence x ∧ canCorruptNaturally x)
    (persistence_suffices : stableExistence x → permanentDuration x)
    (incorruptibility_requirement : stableDurationOfIncorruptibleCreature x → ¬ canCorruptNaturally x)
    : stableButDestructible x → permanentDuration x ∧ ¬ stableDurationOfIncorruptibleCreature x := by
  classical
  aesop

/-- DM L.8 §§2–7. A genuinely continuous process has a successive duration of its own. Suárez also
    allows that a finite spirit could undergo a continuous change. If so, the succession in that spirit
    is sufficient for intrinsic time even without a moving body. -/
theorem dm_50_8_time_of_successive_being {Change : Type u}
    (successiveInSpirit continuousChange hasBodilyBearer successiveDuration intrinsicTime : Change → Prop)
    (m : Change)
    (spiritual_change : successiveInSpirit m → continuousChange m ∧ ¬ hasBodilyBearer m)
    (successive_existence : continuousChange m → successiveDuration m)
    (duration_of_change : successiveDuration m → intrinsicTime m)
    : successiveInSpirit m → intrinsicTime m ∧ ¬ hasBodilyBearer m := by
  classical
  aesop

/-- DM L.9 §§1–9, 14–16, 20–26. The intrinsic time of a process is the duration of that very process.
    Considering the process as continuing gives a different account of the same reality. Its continuity
    precludes analysis as a sequence made up solely of discrete instants. -/
theorem dm_50_9_intrinsic_time_of_motion {Entity : Type u}
    (continuousFlow discreteSeriesOfInstants : Entity → Prop)
    (timeOf intrinsicDurationOf oneAndTheSameProcess differentDescriptions : Entity → Entity → Prop)
    (t m : Entity)
    (time_of_process : timeOf t m → intrinsicDurationOf t m)
    (one_process : intrinsicDurationOf t m → oneAndTheSameProcess t m)
    (different_descriptions : timeOf t m → differentDescriptions t m)
    (continuity_condition : continuousFlow t → ¬ discreteSeriesOfInstants t)
    : (timeOf t m → oneAndTheSameProcess t m ∧ differentDescriptions t m) ∧ (continuousFlow t → ¬
        discreteSeriesOfInstants t) := by
  classical
  aesop

/-- DM L.10 §§2–3, 8–12. Every motion has its own duration. A motion serves as a common clock only if it
    is suitable for comparison and adopted as a standard. In Suárez’s cosmology celestial motion plays
    this role. Its regularity helps explain its suitability. -/
theorem dm_50_10_a_common_clock {Motion : Type u}
    (intrinsicMotion hasOwnDuration commonStandard suitableAsClock adopted : Motion → Prop)
    (m sky : Motion)
    (duration_of_change : intrinsicMotion m → hasOwnDuration m)
    (standard_criterion : ∀ z, commonStandard z ↔ suitableAsClock z ∧ adopted z)
    (standard_adopted : suitableAsClock sky ∧ adopted sky)
    : commonStandard sky ∧ (intrinsicMotion m ∧ ¬ adopted m → hasOwnDuration m ∧ ¬ commonStandard m) := by
  classical
  aesop

/-- DM L.11 §§1–2, 6–13. A common clock tells us how long a physical change takes. Determining speed
    also requires distance. Equal elapsed times can contain different numbers of acts, and Suárez gives
    no reason to make the clock the means by which an angel knows its own persistence. -/
theorem dm_50_11_what_a_clock_measures {Entity : Type u}
    (physicalMotion measurableDuration speedKnownFromComparison spatialMagnitudeKnown : Entity → Prop)
    (sameElapsed sameNumberOfActs durationDeterminesCount : Entity → Entity → Prop)
    (m a b : Entity)
    (timed_motion : physicalMotion m → measurableDuration m)
    (speed_requires_distance : speedKnownFromComparison m → spatialMagnitudeKnown m)
    (equal_elapsed_unequal_counts : sameElapsed a b ∧ ¬ sameNumberOfActs a b)
    (count_determination_test : durationDeterminesCount a b → (sameElapsed a b → sameNumberOfActs a b))
    : (physicalMotion m ∧ ¬ spatialMagnitudeKnown m → measurableDuration m ∧ ¬ speedKnownFromComparison m) ∧
        ¬ durationDeterminesCount a b := by
  classical
  aesop

/-- DM L.12 §§14–16, 21–25. Both stable and successive created durations ground true claims about when
    something exists. The temporal description can differ in sense even where duration adds no separate
    entity. God’s uncreated duration belongs to his essence and falls outside the category. -/
theorem dm_50_12_extension_of_when {Entity : Type u}
    (createdDuration supportsTemporalPredication fallsInTemporalCategory finiteDuration uncreatedEternity :
        Entity → Prop)
    (d e : Entity)
    (time_of_creature : createdDuration d → supportsTemporalPredication d)
    (time_predication : supportsTemporalPredication d → fallsInTemporalCategory d)
    (finitude_condition : fallsInTemporalCategory e → finiteDuration e)
    (uncreated_eternity : uncreatedEternity e → ¬ finiteDuration e)
    : (createdDuration d → fallsInTemporalCategory d) ∧ (uncreatedEternity e → ¬ fallsInTemporalCategory e)
        := by
  classical
  aesop

end Suarez.Accidents
