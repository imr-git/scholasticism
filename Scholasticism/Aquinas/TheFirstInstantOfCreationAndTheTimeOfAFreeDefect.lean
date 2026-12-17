import Scholasticism.Aquinas.NaturalGoodsVoluntaryFaultAndTheReportOfPorphyry
import Scholasticism.Lombard.AngelicInnocenceArguments

namespace Aquinas.Prima

/-- ST I. 63.5, arg. 1 The beginning in the Gospel. -/
theorem johns_murderer_from_the_beginning_places_homicide_at_the_creation_of_the_angel_only_if_the_two_beginnings_coincide
    (Kind : Type)
    (gospelBeginning creation : Kind)
    (homicide fault : Kind → Prop)
    (verse : homicide gospelBeginning)
    (interpretation : gospelBeginning = creation)
    (wicked : ∀ t, homicide t → fault t)
    : fault creation ∧ homicide creation := by
  have v := interpretation ▸ verse
  exact ⟨wicked _ v,v⟩

/-- ST I. 63.5, arg. 2 What Genesis’s division of light represents. -/
theorem the_simultaneity_of_initial_formation_and_light_places_the_fault_at_creation_only_if_the_division_names_an_actual_fault_at_that_instant
    (Kind : Type)
    (creation formed divided : Kind)
    (blessed sin : Kind → Prop)
    (formation : creation = formed)
    (light : formed = divided)
    (actualReading : blessed divided ∧ sin divided)
    : blessed creation ∧ sin creation := by
  simpa [formation,light] using actualReading

/-- ST I. 63.5, arg. 3 Opposition and a shared time. -/
theorem the_availability_of_merit_at_the_first_instant_yields_the_availability_of_fault_only_if_opposed_acts_have_the_same_conditions_of_origin
    (Kind : Type)
    (merit fault : Kind)
    (available : Kind → Prop)
    (opposed : Kind → Kind → Prop)
    (meritorious : available merit)
    (contraries : opposed merit fault)
    (parity : ∀ x y, available x → opposed x y → available y)
    : available fault ∧ available merit := by
  exact ⟨parity _ _ meritorious contraries,meritorious⟩

/-- ST I. 63.5, arg. 4 Where the argument from immediate reward needs a premise. -/
theorem a_fallen_angels_later_fault_excludes_a_right_initial_act_only_if_every_initial_merit_is_already_an_irrevocable_award
    (Person : Type)
    (fallen : Person)
    (firstRight merit confirmed laterFault firstWrong : Person → Prop)
    (later : laterFault fallen)
    (split : firstRight fallen ∨ firstWrong fallen)
    (graceful : ∀ p, firstRight p → merit p)
    (automatic : ∀ p, merit p → confirmed p)
    (unchangeable : ∀ p, confirmed p → ¬ laterFault p)
    : ¬ firstRight fallen ∧ firstWrong fallen := by
  have n := fun h => unchangeable _ (automatic _ (graceful _ h)) later
  exact ⟨n,split.resolve_left n⟩

/-- ST I. 63.5, s. c. Genesis’s universal assessment. -/
theorem the_goodness_of_the_whole_created_order_includes_the_original_nature_of_the_being_later_called_a_demon
    (Person Kind : Type)
    (spirit : Person)
    (origin later : Kind)
    (created : Person → Prop)
    (good evil : Kind → Prop)
    (member : created spirit)
    (assessment : ∀ p, created p → good origin)
    (fault : evil later)
    (contrary : ∀ t, good t → ¬ evil t)
    : (good origin ∧ origin ≠ later) ∧ ¬ (∀ t, evil t) := by
  have g := assessment _ member
  have h := Lombard.an_angel_who_falls_from_goodness_cannot_have_been_evil_throughout origin later good evil g fault contrary
  exact ⟨⟨g,h.1⟩,h.2⟩

/-- ST I. 63.5, co. Augustine and the first opinion. -/
theorem claiming_a_first_voluntary_fault_and_claiming_an_evil_nature_are_distinct_explanations_even_when_both_put_evil_at_the_beginning
    (Kind : Type)
    (refusal evilNature : Kind)
    (placesFaultAtOrigin makesNatureEvil : Kind → Prop)
    (time : placesFaultAtOrigin refusal ∧ placesFaultAtOrigin evilNature)
    (difference : ¬ makesNatureEvil refusal ∧ makesNatureEvil evilNature)
    : refusal ≠ evilNature ∧ ¬ (∀ k, placesFaultAtOrigin k → makesNatureEvil k) := by
  exact ⟨fun e => difference.1 (e ▸ difference.2),fun general => difference.1 (general _ time.1)⟩

/-- ST I. 63.5, co. An earlier cause and a later time. -/
theorem the_moons_being_lit_and_its_lighting_the_air_give_a_counterexample_within_the_proposed_physics_to_a_strict_temporal_order_for_every_causal_series
    (Kind : Type)
    (litMoon litAir : Kind)
    (time : Kind → Nat)
    (succeeds : Kind → Kind → Prop)
    (series : succeeds litAir litMoon)
    (instant : time litAir = time litMoon)
    : succeeds litAir litMoon ∧ ¬ (∀ a b, succeeds b a → time a < time b) := by
  refine ⟨series,fun all => ?_⟩
  have h := all _ _ series
  omega

/-- ST I. 63.5, co. The maker and the first exercise of a power. -/
theorem if_an_operation_begins_with_its_subject_the_initial_defect_would_have_to_come_from_its_maker
    (Person Kind : Type)
    (angel : Person)
    (firstFault fromMaker : Person → Prop)
    (initial faulty : Person → Kind → Prop)
    (witness : ∀ p, firstFault p → (∃ k, initial p k ∧ faulty p k))
    (dependence : ∀ p k, initial p k → faulty p k → fromMaker p)
    (perfection : ¬ fromMaker angel)
    : ¬ firstFault angel ∧ (∀ k, initial angel k → ¬ faulty angel k) := by
  have rule : ∀ p, firstFault p → fromMaker p := by
    intro p h
    obtain ⟨k,i,f⟩ := witness _ h
    exact dependence _ _ i f
  have n := no_first_instant_fault_caused_by_the_creator Person angel firstFault fromMaker rule perfection
  exact ⟨n,fun k i f => perfection (dependence _ _ i f)⟩

/-- ST I. 63.5, ad 1 The start of a history of sin. -/
theorem persisting_in_sin_since_its_onset_allows_a_stage_before_the_onset_at_which_the_agent_exists_without_sinning
    (origin onset : Nat)
    (sins : Nat → Prop)
    (order : origin < onset)
    (before : ∀ t, t < onset → ¬ sins t)
    (since : ∀ t, onset ≤ t → sins t)
    : (¬ sins origin ∧ sins onset) ∧ ¬ (∀ t, origin ≤ t → sins t) := by
  have n := before _ order
  exact ⟨⟨n,since _ (Nat.le_refl _)⟩,fun all => n (all _ (Nat.le_refl _))⟩

/-- ST I. 63.5, ad 2 Foreknowledge and the date of what is known. -/
theorem foreseeing_the_later_fall_at_creation_distinguishes_the_two_groups_without_placing_the_fault_at_the_date_of_the_foreknowledge
    (Kind : Type)
    (origin later : Kind)
    (fault : Kind → Prop)
    (foresees : Kind → Kind → Prop)
    (knowledge : foresees origin later)
    (trueKnowledge : ∀ x y, foresees x y → fault y)
    (creation : ¬ fault origin)
    : (foresees origin later ∧ fault later) ∧ origin ≠ later ∧ ¬ (∀ x y, foresees x y → fault x) := by
  have f := trueKnowledge _ _ knowledge
  exact ⟨⟨knowledge,f⟩,fun e => creation (e ▸ f),fun all => creation (all _ _ knowledge)⟩

/-- ST I. 63.5, ad 3 The limit of the argument from opposites. -/
theorem the_positive_act_of_initial_merit_and_the_defect_of_sin_stand_in_opposed_relations_to_the_agent_who_gives_being
    (Kind : Type)
    (merit fault : Kind)
    (fromGod initial : Kind → Prop)
    (good : initial merit ∧ fromGod merit)
    (defect : ¬ fromGod fault)
    (first : ∀ k, initial k → fromGod k)
    : (initial merit ∧ ¬ initial fault) ∧ merit ≠ fault := by
  exact ⟨⟨good.1,fun h => defect (first _ h)⟩,fun eq => defect (eq ▸ good.2)⟩

/-- ST I. 63.5, ad 4 Whose initial merit reaches its reward?. -/
theorem an_initial_merit_can_fail_to_reach_its_award_if_its_subject_immediately_places_an_impediment_to_fruition
    (Person : Type)
    (fallen faithful : Person)
    (merit awarded obstacle : Person → Prop)
    (initial : merit fallen ∧ merit faithful)
    (fruition : ∀ p, merit p → ¬ obstacle p → awarded p)
    (fall : ¬ awarded fallen)
    (constancy : ¬ obstacle faithful)
    : (merit fallen ∧ obstacle fallen) ∧ awarded faithful ∧ ¬ (∀ p, merit p → awarded p) := by
  have h := the_early_fall_on_the_initial_grace_hypothesis Person fallen merit awarded obstacle initial.1 fruition fall
  exact ⟨⟨initial.1,h⟩,fruition _ initial.2 constancy,fun all => fall (all _ initial.1)⟩

end Aquinas.Prima
