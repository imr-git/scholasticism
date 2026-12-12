import Scholasticism.Aquinas.AngelicNature
import Scholasticism.Aquinas.TheBurialAsWitnessSignAndInterval

namespace Aquinas.WhereTheDescentIsPredicatedAndWhenItEnds

/-- III.52.1, arg. 1. Augustine has found no favorable use of the term inferi. The objector must connect the negative character of the place with the guilt of whoever enters. -/
theorem the_negative_scriptural_name_would_exclude_a_visit_if_entering_implied_fault
    {P : Type}
    (christ : P)
    (enters culpable : P → Prop)
    (innocence : ¬ culpable christ)
    (transfer : ∀ p, enters p → culpable p) :
    ¬ enters christ := fun h => innocence (transfer _ h)

/-- III.52.1, ad 1. Thomas distinguishes an evil of punishment from an evil of fault. The liberator visits those subject to a penalty without a corresponding personal debt. -/
theorem a_penal_location_can_be_visited_by_a_liberator_who_owes_no_penalty
    {P : Type}
    (christ : P)
    (visits owes releases : P → Prop)
    (descent : visits christ)
    (liberator : releases christ)
    (innocence : ¬ owes christ) :
    (visits christ ∧ releases christ) ∧ ¬ (∀ p, visits p → owes p) := ⟨⟨descent,liberator⟩,fun all => innocence (all _ descent)⟩

/-- III.52.1, arg. 2. The objection reasons from the already sufficient Passion. Excluding all further acts additionally requires excluding a special application of that cause. -/
theorem a_common_cause_would_preclude_descent_if_no_particular_application_were_needed
    {P : Type}
    (departed : P)
    (provided needsApplication : P → Prop)
    (passion : provided departed)
    (exclusion : ∀ p, provided p → ¬ needsApplication p) :
    ¬ needsApplication departed := exclusion _ passion

/-- III.52.1, ad 2. Zechariah 9 relates the release to the blood of the covenant. The sacrament for the living and descent for the dead can apply the same source to different people. -/
theorem one_cause_can_be_applied_to_the_living_and_the_departed_through_distinct_means
    {P M : Type}
    (living departed : P)
    (rite descent : M)
    (cause benefits : P → Prop)
    (applies : M → P → Prop)
    (common : ∀ p, cause p)
    (livingRite : applies rite living)
    (visit : applies descent departed)
    (fruit : ∀ m p, cause p → applies m p → benefits p)
    (means : rite ≠ descent) :
    (benefits living ∧ benefits departed) ∧ (∃ a b, a ≠ b ∧ applies a living ∧ applies b departed) := ⟨⟨fruit _ _ (common _) livingRite,fruit _ _ (common _) visit⟩,rite,descent,means,livingRite,visit⟩

/-- III.52.1, arg. 3. The objector reads descent as a movement restricted to bodies, invoking Physics VI. Its definition would exclude an incorporeal soul. -/
theorem a_requirement_of_bodily_motion_would_exclude_descent_of_the_soul
    {E : Type}
    (soul : E)
    (bodily descends : E → Prop)
    (nature : ¬ bodily soul)
    (rule : ∀ e, descends e → bodily e) :
    ¬ descends soul := fun h => nature (rule _ h)

/-- III.52.1, ad 3. The explicit reference to the Prima invokes movement as successive applications of power. Applying the result of I.53.1 to the soul gives a change of presence consistent with incorporeality. -/
theorem the_angelic_account_of_motion_allows_change_of_presence_for_an_incorporeal_soul
    {E R T : Type}
    (soul : E)
    (early late : T)
    (region : T → R)
    (applies : E → T → R)
    (moves : E → T → T → Prop)
    (bodily : E → Prop)
    (initial : applies soul early = region early)
    (subsequent : applies soul late = region late)
    (places : region early ≠ region late)
    (criterion : ∀ a u v, applies a u ≠ applies a v → moves a u v)
    (incorporeal : ¬ bodily soul) :
    moves soul early late ∧ ¬ bodily soul := ⟨Aquinas.Prima.successive_applications_yield_local_motion E R T soul early late region applies moves initial subsequent places criterion,incorporeal⟩

/-- III.52.1, s. c.. The creed names the underworld. The gloss supplies that referent for the lower parts of the earth in Ephesians 4. -/
theorem the_gloss_gives_ephesians_a_referent_matching_the_creeds_descent
    {L : Type}
    (lower underworld : L)
    (visited : L → Prop)
    (paul : visited lower)
    (gloss : lower = underworld) :
    visited underworld := gloss ▸ paul

/-- III.52.2, arg. 1. The objector reads Sirach 24 as referring to local presence throughout the lower parts and includes the region of the condemned in its domain. -/
theorem every_lower_place_would_include_the_region_of_the_condemned
    {L : Type}
    (condemned : L)
    (lower localPresence : L → Prop)
    (wisdom : ∀ l, lower l → localPresence l)
    (inclusion : lower condemned) :
    localPresence condemned := wisdom _ inclusion

/-- III.52.2, ad 1. Thomas reads the next clause of Sirach as restricting illumination to those who hope. The article’s location distinction likewise blocks the inference from an effect to local presence in its recipient region. -/
theorem an_effect_can_reach_a_region_without_giving_every_recipient_illumination
    {E R : Type}
    (soul : E)
    (fathers other : R)
    (presentIn effectsIn : E → R → Prop)
    (hopes light : R → Prop)
    (visit : presentIn soul fathers)
    (reaches : effectsIn soul other)
    (limit : ¬ presentIn soul other)
    (recipients : ∀ r, light r → hopes r)
    (condition : ¬ hopes other) :
    (presentIn soul fathers ∧ ¬ (∀ r, effectsIn soul r → presentIn soul r)) ∧ ¬ light other := ⟨Aquinas.Tertia.presence_through_an_effect_does_not_locate_the_soul_in_every_recipient_region E R soul fathers other presentIn effectsIn visit reaches limit,fun h => condition (recipients _ h)⟩

/-- III.52.2, arg. 2. Acts 2 speaks of pains. Identifying these exclusively with sensible punishment would exclude the fathers, to whom the objector denies that punishment. -/
theorem a_sensory_only_reading_of_the_pains_in_acts_would_exclude_the_fathers
    {P : Type}
    (fathers : P)
    (sensible meant : P → Prop)
    (rest : ¬ sensible fathers)
    (reading : ∀ p, meant p → sensible p) :
    ¬ meant fathers := fun h => rest (reading _ h)

/-- III.52.2, ad 2. Proverbs 13 supplies distress caused by deferred hope. Giving the awaited good removes it. Thomas contrasts this with preventing another kind of pain. -/
theorem providing_delayed_glory_can_end_distress_in_someone_free_of_sensible_punishment
    {P : Type}
    (fathers : P)
    (sensible delayed grant relieved : P → Prop)
    (rest : ¬ sensible fathers)
    (waiting : delayed fathers)
    (glory : grant fathers)
    (relief : ∀ p, delayed p → grant p → relieved p) :
    (relieved fathers ∧ ¬ sensible fathers) ∧ ¬ (∀ p, delayed p → sensible p) := ⟨⟨relief _ waiting glory,rest⟩,fun all => rest (all _ waiting)⟩

/-- III.52.2, arg. 3. The objector reads 1 Peter through Athanasius on the interval of bodily burial. Its conclusion requires identifying the prison and taking the preaching as implying the preacher’s presence there. -/
theorem an_identification_of_the_prison_with_the_condemned_would_fix_the_preachers_location
    {L : Type}
    (prison condemned : L)
    (preached present : L → Prop)
    (peter : preached prison)
    (identification : prison = condemned)
    (localReading : ∀ l, preached l → present l) :
    present condemned := identification ▸ localReading _ peter

/-- III.52.2, ad 3. Aquinas reports the descent interpretation but prefers Augustine on divine preaching through Noah and the just in their lifetime. This interpretation dates the preaching before the interval in the creed. -/
theorem the_preaching_in_the_days_of_noah_cannot_be_dated_to_the_burial
    {T : Type}
    (noah burial preaching : T)
    (chronology : noah ≠ burial)
    (augustine : preaching = noah) :
    preaching ≠ burial := fun h => chronology (augustine.symm.trans h)

/-- III.52.2, arg. 4. The objection adds to Augustine’s account of benefit to the suffering the assumption that their location can only be that of the damned. -/
theorem augustines_argument_about_relief_would_locate_the_visit_if_all_pain_had_one_location
    {L : Type}
    (destination damned : L)
    (pain : L → Prop)
    (purpose : pain destination)
    (restriction : ∀ l, pain l → l = damned) :
    destination = damned := restriction _ purpose

/-- III.52.2, ad 4. The reply distinguishes Abraham’s bosom as a condition of rest from its former deprivation of the vision. Rest can continue while the delay ends. -/
theorem rest_from_sensible_pain_does_not_entail_the_presence_or_absence_of_delayed_glory
    {T : Type}
    (before after : T)
    (rests lacksVision : T → Prop)
    (former : rests before ∧ lacksVision before)
    (later : rests after ∧ ¬ lacksVision after) :
    (rests before ∧ rests after) ∧ ¬ (∀ t, rests t → lacksVision t) := ⟨⟨former.1,later.1⟩,fun all => later.2 (all _ later.1)⟩

/-- III.52.2, arg. 5. Job’s expression of depth must name the lowest absolutely to support the objector’s identification of his location. -/
theorem jobs_depth_identifies_the_lowest_region_only_under_an_absolute_reading
    {L : Type}
    (jobsDepth lowest : L)
    (occupiedByJob : L → Prop)
    (job : occupiedByJob jobsDepth)
    (reading : jobsDepth = lowest) :
    occupiedByJob lowest := reading ▸ job

/-- III.52.2, ad 5. Gregory compares height with different points of reference. What lies below the earth can still have a lower region below it. -/
theorem below_the_surface_and_above_a_deeper_region_are_compatible_comparisons
    (surface fathers deeper : Nat)
    (a : fathers < surface)
    (b : deeper < fathers) :
    fathers < surface ∧ ¬ (∀ d, ¬ d < fathers) := ⟨a,fun all => all deeper b⟩

/-- III.52.2, s. c.. Job 10 describes the place as dark. On a reading of presence equivalent to fellowship with darkness the opposition in 2 Corinthians 6 excludes the light there. -/
theorem pauls_opposition_of_darkness_to_light_applies_to_jobs_land_on_a_common_reading_of_darkness
    {L : Type}
    (region : L)
    (darkness fellowshipWithLight : L → Prop)
    (job : darkness region)
    (paul : ∀ l, darkness l → ¬ fellowshipWithLight l) :
    ¬ fellowshipWithLight region := paul _ job

/-- III.52.3, arg. 1. The body belongs to the human nature and is outside the lower region. This refutes distributive presence of every part of that nature. -/
theorem the_body_in_the_tomb_is_a_counterinstance_to_location_of_every_constituent_below
    {P : Type}
    (body : P)
    (constituent below : P → Prop)
    (part : constituent body)
    (tomb : ¬ below body) :
    ¬ (∀ p, constituent p → below p) := fun all => tomb (all _ part)

/-- III.52.3, ad 1. The reply distinguishes a constituent of the assumed nature from a constituent of the uncreated person. The article’s personal predication rule can be applied despite the body’s different location. -/
theorem the_whole_person_through_the_soul_can_be_present_where_the_body_is_absent
    {P R : Type}
    (christ soul body : P)
    (region : R)
    (atPart personallyAt : P → R → Prop)
    (there : atPart soul region)
    (tomb : ¬ atPart body region)
    (union : ∀ r, atPart soul r → personallyAt christ r) :
    personallyAt christ region ∧ ¬ atPart body region := Aquinas.Tertia.the_whole_person_can_be_present_according_to_a_part_without_every_part_being_there P R christ soul body region atPart personallyAt there tomb union

/-- III.52.3, arg. 2. The objection requires union of parts for the wholeness of the human composite. This excludes complete composition while the soul and body are separate. -/
theorem separation_of_parts_excludes_the_wholeness_of_the_living_composite
    {T : Type}
    (interval : T)
    (joined complete : T → Prop)
    (death : ¬ joined interval)
    (constitution : ∀ t, complete t → joined t) :
    ¬ complete interval := fun h => death (constitution _ h)

/-- III.52.3, ad 2. Aquinas distinguishes the complete personal subject from a nature lacking its living composition at the same time. The negative condition concerns the relation of its constituents. -/
theorem continued_personal_wholeness_is_compatible_with_incomplete_human_composition
    {T : Type}
    (interval : T)
    (entirePerson completeNature joined : T → Prop)
    (abiding : entirePerson interval)
    (death : ¬ joined interval)
    (needed : ∀ t, completeNature t → joined t) :
    (entirePerson interval ∧ ¬ completeNature interval) ∧ ¬ (∀ t, entirePerson t → completeNature t) := by
  have lost : ¬ completeNature interval := fun h => death (needed _ h)
  exact ⟨⟨abiding,lost⟩,fun all => lost (all _ abiding)⟩

/-- III.52.3, arg. 3. Under circumscription no component can be elsewhere. The body in the tomb defeats the spatially exhaustive interpretation of total presence below. -/
theorem a_constituent_outside_a_place_excludes_exhaustive_spatial_enclosure
    {P : Type}
    (flesh : P)
    (belongs outside : P → Prop)
    (enclosed : Prop)
    (part : belongs flesh ∧ outside flesh)
    (criterion : enclosed → (∀ p, belongs p → ¬ outside p)) :
    ¬ enclosed := fun h => criterion h _ part.1 part.2

/-- III.52.3, ad 3. Aquinas takes divine personal presence to extend to every location. The existence of two places suffices to exclude spatial confinement to a single one, even where the subject is wholly present. -/
theorem universal_personal_presence_does_not_permit_one_place_to_circumscribe_it
    {L : Type}
    (a b : L)
    (present : L → Prop)
    (immensity : ∀ l, present l)
    (places : a ≠ b) :
    (present a ∧ present b) ∧ ¬ (∀ x y, present x → present y → x = y) := ⟨⟨immensity _,immensity _⟩,fun only => places (only _ _ (immensity _) (immensity _))⟩

/-- III.52.3, s. c.. The sermon transmitted under Augustine’s name attributes the personal whole to the Son in several places. Two distinct locations are enough to clarify its use of totus. -/
theorem the_creedal_sermons_repeated_totus_names_one_subject_in_more_than_one_place
    {L : Type}
    (below paradise : L)
    (wholeSonAt : L → Prop)
    (sermon : wholeSonAt below ∧ wholeSonAt paradise)
    (places : below ≠ paradise) :
    ∃ a b, a ≠ b ∧ wholeSonAt a ∧ wholeSonAt b := ⟨below,paradise,places,sermon.1,sermon.2⟩

/-- III.52.4, arg. 1. The objection cites Sirach about the ease of an immediate gift. It infers instant departure from an assumption that immediate fulfillment leaves no further purpose for staying. -/
theorem rapid_fulfillment_would_end_every_reason_to_stay_if_the_first_effect_exhausted_the_purpose
    {T : Type}
    (entry : T)
    (accomplished reasonToStay : T → Prop)
    (immediate : accomplished entry)
    (exhaustive : ∀ t, accomplished t → ¬ reasonToStay t) :
    ¬ reasonToStay entry := exhaustive _ immediate

/-- III.52.4, ad 1. The fathers receive glory at entry and depart later. The distinction of dates shows how emancipation can be immediate in one respect and eventual in another. -/
theorem the_immediate_grant_of_glory_can_precede_a_later_local_departure
    {T : Type}
    (entry later : T)
    (enjoysGlory departed : T → Prop)
    (light : enjoysGlory entry)
    (remains : ¬ departed entry)
    (exitTime : departed later) :
    (enjoysGlory entry ∧ ¬ departed entry) ∧ entry ≠ later := ⟨⟨light,remains⟩,fun same => remains (same.symm ▸ exitTime)⟩

/-- III.52.4, arg. 2. The objector takes the removal of bars to complete the visitor’s work. The inference that the stay ended needs the assumption that continuing presence presupposes a barrier. -/
theorem instant_removal_of_the_bars_would_end_a_stay_that_required_an_outstanding_obstacle
    {T : Type}
    (time : T)
    (blocked stays : T → Prop)
    (instant : ¬ blocked time)
    (outstanding : ∀ t, stays t → blocked t) :
    ¬ stays time := fun h => instant (outstanding _ h)

/-- III.52.4, ad 2. The bars stand for an inherited impediment. Its end establishes permission to go. It leaves open the duration of a stay chosen for another purpose. -/
theorem a_visitor_may_remain_voluntarily_after_the_impediment_to_exit_has_been_removed
    {T : Type}
    (time : T)
    (blocked stays canLeave : T → Prop)
    (removed : ¬ blocked time)
    (freedom : ∀ t, ¬ blocked t → canLeave t)
    (will : stays time) :
    (canLeave time ∧ stays time) ∧ ¬ (∀ t, stays t → blocked t) := ⟨⟨freedom _ removed,will⟩,fun all => removed (all _ will)⟩

/-- III.52.4, arg. 3. Luke 23 promises paradise on that day. If the two designations indicated disjoint locations in the same sense, the promise would exclude staying below. -/
theorem the_promise_of_paradise_would_exclude_staying_below_on_an_exclusively_local_reading
    {T : Type}
    (today : T)
    (paradise below : T → Prop)
    (luke : paradise today)
    (exclusive : ∀ t, paradise t → ¬ below t) :
    ¬ below today := exclusive _ luke

/-- III.52.4, ad 3. Aquinas understands paradise promised to the companion through enjoyment of divine glory. The promise can thus be fulfilled in a location called the underworld. -/
theorem paradise_as_the_reward_of_vision_can_be_predicated_in_the_location_of_the_descent
    {P : Type}
    (companion : P)
    (below enjoysGlory inParadise : P → Prop)
    (place : below companion)
    (reward : enjoysGlory companion)
    (interpretation : ∀ p, enjoysGlory p → inParadise p) :
    (below companion ∧ inParadise companion) ∧ ¬ (∀ p, below p → ¬ inParadise p) := by
  have promise := interpretation _ reward
  exact ⟨⟨place,promise⟩,fun all => all _ place promise⟩

/-- III.52.4, s. c.. Peter joins resurrection and the loosening of pains. The reading which synchronizes them yields a common endpoint for the soul and the body. -/
theorem the_reading_of_acts_coordinates_a_single_terminus_for_resurrection_and_release
    {T : Type}
    (rising release : T)
    (bodyRises soulLeaves : T → Prop)
    (acts : bodyRises rising)
    (releaseEvent : soulLeaves release)
    (timing : release = rising) :
    ∃ t, bodyRises t ∧ soulLeaves t := ⟨rising,acts,timing ▸ releaseEvent⟩

end Aquinas.WhereTheDescentIsPredicatedAndWhenItEnds
