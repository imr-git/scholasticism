import Scholasticism.Aquinas.ThePlaceOfTheAngelsAndTheScopeOfTheirGovernance
import Scholasticism.Lombard.AngelicInnocenceArguments
import Scholasticism.Aquinas.TertiaConception

namespace Aquinas.Prima

/-- ST I. 62.1, arg. 1 The language of perseverance. -/
theorem perseverance_in_a_good_received_at_creation_locates_that_good_at_creation_without_yet_deciding_which_beatitude_it_was
    (Person Kind : Type)
    (angel : Person)
    (received : Kind)
    (continues hasAtOrigin : Person → Kind → Prop)
    (byChoice fixedByNature : Person → Prop)
    (fidelity : continues angel received ∧ byChoice angel)
    (continuity : ∀ x g, continues x g → hasAtOrigin x g)
    (mutable : ¬ fixedByNature angel)
    : hasAtOrigin angel received ∧ (byChoice angel ∧ ¬ fixedByNature angel) := by
  exact ⟨continuity _ _ fidelity.1,fidelity.2,mutable⟩

/-- ST I. 62.1, arg. 2 The example of formed bodily things. -/
theorem a_bodys_initial_perfection_implies_an_angels_immediate_fruition_only_if_perfection_is_transferred_under_that_same_description
    (Person : Type)
    (body angel : Person)
    (initialPerfect enjoys : Person → Prop)
    (nobler : Person → Person → Prop)
    (formed : initialPerfect body)
    (rank : nobler angel body)
    (elevation : ∀ x y, nobler x y → initialPerfect y → initialPerfect x)
    (identification : initialPerfect angel → enjoys angel)
    : initialPerfect angel ∧ enjoys angel := by
  have h := elevation _ _ rank formed
  exact ⟨h,identification h⟩

/-- ST I. 62.1, arg. 3 Morning at the beginning. -/
theorem the_proposed_identification_of_morning_knowledge_with_essential_vision_is_what_yields_initial_glory_from_the_six_days
    (Kind : Type)
    (origin : Kind)
    (morning inWord byEssence glory : Kind → Prop)
    (first : morning origin)
    (interpretation : ∀ t, morning t → inWord t)
    (proposed : ∀ t, inWord t → byEssence t)
    (fruit : ∀ t, byEssence t → glory t)
    : inWord origin ∧ glory origin := by
  have k := interpretation _ first
  exact ⟨k,fruit _ (proposed _ k)⟩

/-- ST I. 62.1, s. c. The fall as a test of stability. -/
theorem an_actual_fall_excludes_initial_confirmation_for_the_fallen_angel_and_refutes_a_universal_claim_of_initial_glory
    (Person : Type)
    (fallen : Person)
    (angel falls confirmed initiallyGlorious : Person → Prop)
    (witness : angel fallen ∧ falls fallen)
    (stability : ∀ x, confirmed x → ¬ falls x)
    (beatitude : ∀ x, initiallyGlorious x → confirmed x)
    : (¬ confirmed fallen ∧ ¬ initiallyGlorious fallen) ∧ ¬ (∀ x, angel x → initiallyGlorious x) := by
  have n : ¬ confirmed fallen := fun c => stability _ c witness.2
  have g : ¬ initiallyGlorious fallen := fun b => n (beatitude _ b)
  exact ⟨⟨n,g⟩,fun f => g (f _ witness.1)⟩

/-- ST I. 62.1, co. Which good counts as the last perfection?. -/
theorem the_natural_perfections_due_at_creation_can_all_be_present_while_a_further_perfection_due_in_glory_is_still_absent
    (Kind : Type)
    (vision : Kind)
    (naturalDue finalDue held : Kind → Prop)
    (complete : ∀ g, naturalDue g → held g)
    (glory : finalDue vision)
    (later : ¬ held vision)
    : ((∀ g, naturalDue g → held g) ∧ ¬ (∀ g, finalDue g → held g)) ∧ ¬ naturalDue vision := by
  have c := Lombard.present_completeness_for_a_stage_does_not_imply_glorified_completeness vision naturalDue finalDue held complete glory later
  exact ⟨c,fun h => later (complete _ h)⟩

/-- ST I. 62.1, co. Why the qualification about angelic creation matters. -/
theorem immediate_natural_insight_and_the_absence_of_initial_glory_are_compatible_without_making_a_delay_logically_necessary_for_every_created_intellect
    (Person : Type)
    (angel christ : Person)
    (createdIntellect naturalComplete fullGrace graceInAct firstVision : Person → Prop)
    (subjects : createdIntellect angel ∧ createdIntellect christ)
    (angelic : naturalComplete angel ∧ ¬ firstVision angel)
    (fullness : fullGrace christ)
    (operation : graceInAct christ)
    (seeing : ∀ x, fullGrace x → graceInAct x → firstVision x)
    : (naturalComplete angel ∧ ¬ firstVision angel ∧ firstVision christ) ∧ ¬ (∀ x, createdIntellect x → ¬ firstVision x) := by
  have v := Aquinas.Tertia.perfect_grace_in_act_furnishes_the_argument_for_vision_at_conception Person christ fullGrace graceInAct firstVision fullness operation seeing
  exact ⟨⟨angelic.1,angelic.2,v⟩,fun f => f _ subjects.2 v⟩

/-- ST I. 62.1, ad 1 Which beatitude the opening authority names. -/
theorem natural_innocence_can_supply_the_good_originally_possessed_even_where_certainty_and_consummate_beatitude_are_absent
    (Person : Type)
    (angel : Person)
    (natural certain blessed guilty miserable : Person → Prop)
    (original : natural angel)
    (uncertain : ¬ certain angel)
    (innocent : ¬ guilty angel)
    (consummation : ∀ p, blessed p → certain p)
    (penalty : ∀ p, miserable p → guilty p)
    : natural angel ∧ (¬ blessed angel ∧ ¬ miserable angel) := by
  have h := Lombard.an_uncertain_innocent_angel_lacks_full_beatitude_without_being_miserable angel certain blessed guilty miserable uncertain innocent consummation penalty
  exact ⟨original,h⟩

/-- ST I. 62.1, ad 2 What was present in the earth. -/
theorem a_first_germinative_power_and_a_later_visible_plant_refute_the_transfer_of_every_later_perfection_back_to_the_beginning
    (Kind : Type)
    (first growth : Kind)
    (causalPower visiblePlant : Kind → Prop)
    (root : causalPower first)
    (notSprouted : ¬ visiblePlant first)
    (later : visiblePlant growth)
    : (causalPower first ∧ ¬ visiblePlant first) ∧ first ≠ growth ∧ ¬ (∀ t, causalPower t → visiblePlant t) := by
  exact ⟨⟨root,notSprouted⟩,fun e => notSprouted (e ▸ later),fun f => notSprouted (f _ root)⟩

/-- ST I. 62.1, ad 3 Two ways of knowing in the Word. -/
theorem knowing_the_word_and_its_effects_by_a_created_likeness_does_not_supply_the_essential_medium_of_glorious_morning_knowledge
    (Kind : Type)
    (origin glory : Kind)
    (throughImage seesEssence knowsInWord : Kind → Prop)
    (initial : throughImage origin ∧ ¬ seesEssence origin)
    (beatitude : seesEssence glory)
    (likeness : ∀ t, throughImage t → knowsInWord t)
    (vision : ∀ t, seesEssence t → knowsInWord t)
    : (knowsInWord origin ∧ knowsInWord glory) ∧ origin ≠ glory ∧ ¬ (∀ t, knowsInWord t → seesEssence t) := by
  have k := likeness _ initial.1
  exact ⟨⟨k,vision _ beatitude⟩,fun e => initial.2 (e ▸ beatitude),fun f => initial.2 (f _ k)⟩

end Aquinas.Prima
