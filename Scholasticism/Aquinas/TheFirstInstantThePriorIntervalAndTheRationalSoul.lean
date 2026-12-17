import Scholasticism.Aquinas.NaturalFiliationAdoptionAndThePreparationOfMatter

namespace Aquinas.TheFirstInstantThePriorIntervalAndTheRationalSoul

/-- III.33.1, arg. 1. John 2 speaks of forty-six years. The objection invokes Augustine’s interpretation of the number in days and understands perfection solely as first formation. Transferring the duration to this first moment depends on that identification. -/
theorem the_temple_figure_yields_a_duration_for_first_formation_only_if_perfection_means_first_formation_alone
    {E : Type}
    (duration : E → Nat)
    (growthToMeasure formed : E)
    (figure : duration growthToMeasure = 46)
    (identification : growthToMeasure = formed) :
    duration formed = 46 := identification ▸ figure

/-- III.33.1, ad 1. Aquinas includes growth to the relevant measure in the perfection discussed by Augustine. A numerical model with no interval for the first change and a positive interval thereafter distinguishes the duration of the whole from the duration of formation alone. -/
theorem a_positive_duration_of_growth_need_not_be_a_positive_duration_of_the_initial_formation
    (formation growth total : Nat)
    (instant : formation = 0)
    (later : 0 < growth)
    (whole : total = formation + growth) :
    0 < total ∧ total ≠ formation := by omega

/-- III.33.1, arg. 2. The objection notes that local movement of bodily parts takes time. The argument requires that movement’s time to count inside the duration of the formation of the body. -/
theorem if_every_prior_local_motion_were_part_of_formation_its_duration_would_be_a_lower_bound_for_formation
    (travel formation : Nat)
    (motion : 0 < travel)
    (included : travel ≤ formation) :
    0 < formation := Nat.lt_of_lt_of_le motion included

/-- III.33.1, ad 2. Aquinas calls the local movement a preamble. Represent the journey by its beginning and end, and locate formation at the latter boundary. This allows a genuinely earlier beginning and the same endpoint for completed preparation and formation. -/
theorem the_end_of_preparatory_motion_can_coincide_with_a_change_at_the_boundary_of_the_interval
    {T : Type}
    (before : T → T → Prop)
    (start terminus formation : T)
    (movement : before start terminus)
    (boundary : formation = terminus) :
    before start formation ∧ formation = terminus := ⟨boundary ▸ movement,boundary⟩

/-- III.33.1, arg. 3. The objection postulates a last instant of the earlier state and a distinct first instant of the later one. If the two are strictly ordered in dense time, a point between them follows. The reply rejects assignment of that earlier last instant. -/
theorem two_distinct_ordered_instants_in_a_dense_time_would_leave_an_instant_between_them
    {T : Type}
    (before : T → T → Prop)
    (lastEarlier firstLater : T)
    (sequence : before lastEarlier firstLater)
    (density : ∀ a b, before a b → ∃ c, before a c ∧ before c b) :
    ∃ c, before lastEarlier c ∧ before c firstLater := density _ _ sequence

/-- III.33.1, ad 3. Aquinas assigns a last span of time during which the prior material persists but no last instant before transition. Density supplies a later instant still below the boundary for every candidate. The state at the boundary can therefore be the formed state without a gap. -/
theorem the_open_interval_before_formation_has_no_greatest_instant_even_when_the_formed_state_has_a_first_boundary
    {T : Type}
    (before : T → T → Prop)
    (formed : T → Prop)
    (boundary : T)
    (density : ∀ x y, before x y → ∃ z, before x z ∧ before z y)
    (onset : formed boundary)
    (prior : ∀ x, before x boundary → ¬ formed x) :
    (formed boundary ∧ (∀ x, before x boundary → ¬ formed x)) ∧ ¬ (∃ last, before last boundary ∧ (∀ z, before z boundary → ¬ before last z)) := by
  refine ⟨⟨onset,prior⟩,?_⟩
  rintro ⟨last,below,maximum⟩
  obtain ⟨z,later,stillBelow⟩ := density _ _ below
  exact maximum z stillBelow later

/-- III.33.1, arg. 4. Luke describes later growth. The objection transfers the time taken by ordinary growth to the first formation because both operations normally belong to nutritive life. The claim that both have the same duration is independent of that classification. -/
theorem a_temporal_measure_for_growth_transfers_to_first_formation_only_if_both_proceed_by_the_same_kind_of_agency
    {E : Type}
    (naturalOperation successive : E → Prop)
    (growth formation : E)
    (nourishment : naturalOperation growth ∧ naturalOperation formation)
    (luke : successive growth)
    (parity : ∀ a b, naturalOperation a → naturalOperation b → successive a → successive b) :
    successive formation := parity _ _ nourishment.1 nourishment.2 luke

/-- III.33.1, ad 4. The reply distinguishes growth through the power of the human soul from formation attributed to infinite divine power. A duration in the former accordingly need not set a lower bound for that of the latter. -/
theorem the_usual_growth_of_the_formed_body_and_the_extraordinary_initial_formation_can_have_different_temporal_profiles
    {E : Type}
    (naturalGrowth divineFormation successive : E → Prop)
    (growth formation : E)
    (history : naturalGrowth growth ∧ divineFormation formation)
    (ordinary : ∀ e, naturalGrowth e → successive e)
    (different : ¬ successive formation) :
    (successive growth ∧ ¬ successive formation) ∧ divineFormation formation := ⟨⟨ordinary _ history.1,different⟩,history.2⟩

/-- III.33.1, s. c.. Gregory’s Moralia describes the Word present in the womb and the Word made flesh there immediately. Aquinas takes the paired descriptions of the same initial event as testimony against an intervening time before assumption. -/
theorem gregorys_immediate_word_in_the_womb_and_word_made_flesh_locate_both_claims_at_that_moment
    {T : Type}
    (present incarnate : T → Prop)
    (beginning : T)
    (gregory : present beginning ∧ incarnate beginning) :
    ∃ t, present t ∧ incarnate t := ⟨beginning,gregory⟩

/-- III.33.2, arg. 1. The objector reads Leo as assigning the same principle to animation of Christ’s flesh and ours. Inferring an equal delay requires understanding principle as the same chronological measure. -/
theorem the_objection_from_leos_shared_principle_requires_the_same_elapsed_time_as_well_as_the_same_requirement_for_animation
    {B : Type}
    (timeToAnimation : B → Nat)
    (christ ordinary : B)
    (elapsed : 0 < timeToAnimation ordinary)
    (sharedTime : timeToAnimation christ = timeToAnimation ordinary) :
    0 < timeToAnimation christ := sharedTime ▸ elapsed

/-- III.33.2, ad 1. Aquinas distinguishes the requirement of bodily disposition from the time it takes each subject to reach it. If animation occurs as soon as each subject is disposed, a difference between the two times of disposition carries over to times of animation without changing that rule. -/
theorem one_rule_for_animation_at_disposition_is_consistent_with_arriving_at_that_disposition_at_different_times
    {B T : Type}
    (disposedAt animatedAt : B → T)
    (christ other : B)
    (principle : ∀ b, animatedAt b = disposedAt b)
    (different : disposedAt christ ≠ disposedAt other) :
    animatedAt christ ≠ animatedAt other := fun same => different ((principle _).symm.trans (same.trans (principle _)))

/-- III.33.2, arg. 2. The objector reasons from a normal bodily measure to the necessary measure for Christ at the beginning. A body smaller than a fixed threshold would be excluded if that threshold applies universally. The reply permits a range of suitable measures. -/
theorem the_objection_from_size_requires_one_fixed_threshold_for_every_body_capable_of_animation
    {B : Type}
    (size : B → Nat)
    (animated : B → Prop)
    (early : B)
    (threshold : Nat)
    (less : size early < threshold)
    (minimum : ∀ b, animated b → threshold ≤ size b) :
    ¬ animated early := fun a => Nat.not_le_of_gt less (minimum _ a)

/-- III.33.2, ad 2. Aquinas argues that the amount suitable for animation admits latitude. For two ordered measures both within the admitted bounds, the first can qualify though smaller than the second. This is the interval claim in the medieval argument. -/
theorem a_range_of_suitable_sizes_can_contain_an_earlier_smaller_size_and_a_later_larger_one
    (lower earlier later upper : Nat)
    (low : lower ≤ earlier)
    (growth : earlier < later)
    (high : later ≤ upper) :
    (lower ≤ earlier ∧ earlier ≤ upper) ∧ (lower ≤ later ∧ later ≤ upper) ∧ earlier ≠ later := by omega

/-- III.33.2, arg. 3. Aristotle’s ordinary succession from life to animality to humanity is read as three temporal steps. A strict temporal order between the first and last times excludes their identity; the dispute concerns the application of that account in this case. -/
theorem a_succession_of_imperfect_and_perfect_forms_requires_more_than_one_time_only_if_the_order_is_temporal
    {T : Type}
    (before : T → T → Prop)
    (living animal human : T)
    (first : before living animal)
    (next : before animal human)
    (trans : ∀ a b c, before a b → before b c → before a c)
    (irrefl : ∀ t, ¬ before t t) :
    living ≠ human := by
  intro same
  subst human
  exact irrefl living (trans _ _ _ first next)

/-- III.33.2, ad 3. Aquinas claims the body of Christ is fully disposed at its first instant and so immediately receives the rational soul. The argument does not deny the successive order he takes to characterize ordinary human formation. -/
theorem a_sequence_in_ordinary_preparation_does_not_exclude_an_initial_perfect_disposition_at_the_extraordinary_conception
    {T : Type}
    (disposed animated : T → Prop)
    (first : T)
    (extraordinary : disposed first)
    (immediate : ∀ t, disposed t → animated t) :
    (disposed first ∧ animated first) ∧ ¬ (∀ t, disposed t → ¬ animated t) := by
  have soul := immediate _ extraordinary
  exact ⟨⟨extraordinary,soul⟩,fun opposite => opposite _ extraordinary soul⟩

/-- III.33.2, s. c.. John Damascene’s repeated simultaneously joins flesh, flesh of the Word, and flesh animated by a rational soul. Lombard III.3 c.1 draws on the same testimony. Applied at this conception, that result supplies both positive predicates at the beginning and excludes an interval of animated but unassumed flesh. -/
theorem damascenes_three_simultaneous_descriptions_exclude_a_stage_of_animated_flesh_not_yet_belonging_to_the_word
    {T : Type}
    (beginning : T)
    (flesh animated assumed : T → Prop)
    (onset : flesh beginning)
    (humanSoul : ∀ t, flesh t → animated t)
    (union : ∀ t, flesh t → assumed t) :
    (flesh beginning ∧ animated beginning ∧ assumed beginning) ∧ ¬ (∃ t, flesh t ∧ animated t ∧ ¬ assumed t) := by
  have prior := Lombard.simultaneous_animation_and_assumption_exclude_an_intervening_unassumed_stage beginning flesh animated assumed onset humanSoul union
  exact ⟨⟨onset,prior.1⟩,prior.2⟩

end Aquinas.TheFirstInstantThePriorIntervalAndTheRationalSoul
