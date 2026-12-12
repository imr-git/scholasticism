import Scholasticism.Aquinas.TheHabitTheFinishedWorkAndTheDifficultyOfContinuingDisputed

namespace Aquinas.ExternalImpedimentsTheMutableWillAndTheGiftOfPerseveranceDisputed

/-- II-II.137.3, arg. 1. The objector takes constancy’s connection with patience and patience’s difference from perseverance. A negative conclusion requires an additional exclusivity premise about the relations themselves. -/
theorem a_connection_with_patience_through_sorrow_excludes_perseverance_only_if_affiliations_are_exclusive
    {V : Type}
    (relatedTo : V → V → Prop)
    (constancy patience perseverance : V)
    (first : relatedTo constancy patience)
    (different : patience ≠ perseverance)
    (unique : ∀ v a b, relatedTo v a → relatedTo v b → a = b) :
    ¬ relatedTo constancy perseverance := fun h => different (unique constancy patience perseverance first h)

/-- II-II.137.3, arg. 2. The objection treats sustained work on small things as easy. A small work that truly continues to be difficult supplies a counterexample to its universal restriction. -/
theorem limiting_constancy_to_great_external_works_would_exclude_a_long_but_modest_work_only_under_an_absolute_scale
    {A : Type}
    (modest difficultToContinue : A → Prop)
    (task : A)
    (size : modest task)
    (duration : difficultToContinue task) :
    ¬ (∀ a, modest a → ¬ difficultToContinue a) := fun h => h task size duration

/-- II-II.137.3, arg. 3. The objector takes Macrobius’s account to distinguish constancy from firmness understood as perseverance. This defeats the proposed relationship only if every such affiliation is identity. -/
theorem macrobiuss_distinct_names_rule_out_affiliation_only_if_related_virtues_must_be_identical
    {V : Type}
    (affiliated : V → V → Prop)
    (constancy perseverance : V)
    (macrobius : constancy ≠ perseverance)
    (identity : ∀ a b, affiliated a b → a = b) :
    ¬ affiliated constancy perseverance := fun h => macrobius (identity constancy perseverance h)

/-- II-II.137.3, s. c.. The contrary connects standing firm to Andronicus’s definition of perseverance. The result is an agreement of the two virtues in the common end while leaving their respective difficulties to be specified. -/
theorem andronicuss_description_of_remaining_in_good_supplies_the_common_end_of_constancy_and_perseverance
    {V E : Type}
    (directedTo : V → E → Prop)
    (constancy perseverance : V)
    (steadfastGood : E)
    (constancyEnd : directedTo constancy steadfastGood)
    (andronicus : directedTo perseverance steadfastGood) :
    ∃ e, directedTo constancy e ∧ directedTo perseverance e := ⟨steadfastGood,constancyEnd,andronicus⟩

/-- II-II.137.3, ad 1. The reply treats an exterior obstacle as an occasion of sorrow. Constancy’s end is steadfast adherence to good. Aquinas gives agreement in the end greater weight, so the judgment of affinity uses two independently named relations. -/
theorem constancy_can_agree_with_patience_in_its_difficulty_and_with_perseverance_in_its_end
    {V : Type}
    (sameEnd sharesDifficulty closerTo : V → V → Prop)
    (constancy patience perseverance : V)
    (endOfWork : sameEnd constancy perseverance)
    (sadness : sharesDifficulty constancy patience)
    (priorityOfEnd : ∀ v a b, sameEnd v a → sharesDifficulty v b → closerTo v a) :
    closerTo constancy perseverance ∧ sharesDifficulty constancy patience := ⟨priorityOfEnd constancy perseverance patience endOfWork sadness,sadness⟩

/-- II-II.137.3, ad 2. The reply allows difficulty through the scale of a great work and also through continuing a modest one. The earlier rule for duration applies to two works of one kind, even if their material grandeur is the same. -/
theorem two_works_of_the_same_modest_kind_can_differ_by_the_difficulty_that_arises_from_long_continuance
    {A K : Type}
    (kind : A → K)
    (prolonged : A → Prop)
    (brief extended : A)
    (typeOfWork : kind brief = kind extended)
    (short : ¬ prolonged brief)
    (long : prolonged extended) :
    ¬ (∀ x y, kind x = kind y → (prolonged x ↔ prolonged y)) := Aquinas.PerseveranceAndDuration.duration_can_add_a_difficulty_beyond_the_kind_of_act kind prolonged brief extended typeOfWork short long

/-- II-II.137.3, ad 3. Aquinas distinguishes the grounds of difficulty even where the end of remaining firm is shared. The earlier counterexample blocks an identification of prolonged work with externally obstructed work. -/
theorem duration_can_hinder_perseverance_in_the_absence_of_any_external_interruption
    {A : Type}
    (difficultByDuration externallyOpposed : A → Prop)
    (work : A)
    (duration : difficultByDuration work)
    (quiet : ¬ externallyOpposed work) :
    ¬ (∀ a, difficultByDuration a → externallyOpposed a) := Aquinas.PerseveranceAndDuration.constancy_and_perseverance_can_differ_in_the_source_of_the_hindrance difficultByDuration externallyOpposed work duration quiet

/-- II-II.137.4, arg. 1. The objector invokes Cicero’s comparison of habit and nature. The respondeo’s distinction applies to the person who chooses to continue while still able to turn away. It blocks the transition from present choice to secured execution. -/
theorem a_habitual_inclination_operating_in_the_manner_of_nature_does_not_by_itself_fix_every_future_free_choice
    {P : Type}
    (choosesToContinue securedByChoiceAlone canStillTurn : P → Prop)
    (person : P)
    (choice : choosesToContinue person)
    (freedom : canStillTurn person)
    (secured : ∀ p, securedByChoiceAlone p → ¬ canStillTurn p) :
    ∃ p, choosesToContinue p ∧ ¬ securedByChoiceAlone p := Aquinas.PerseveranceAndDuration.choosing_to_continue_does_not_secure_the_whole_future_execution choosesToContinue securedByChoiceAlone canStillTurn person choice freedom secured

/-- II-II.137.4, arg. 2. The objection cites Romans 5 and Augustine on Adam. A subject can be able to continue and yet freely fail to do so. This defeats a comparison that treats a gift of ability already as a gift of the completed act. -/
theorem the_comparison_of_christ_and_adam_in_romans_requires_distinguishing_the_ability_to_continue_from_actual_continuance
    {P : Type}
    (ableToContinue actuallyContinues : P → Prop)
    (Adam : P)
    (capacity : ableToContinue Adam)
    (narrative : ¬ actuallyContinues Adam) :
    ¬ (∀ p, ableToContinue p → actuallyContinues p) := fun h => narrative (h Adam capacity)

/-- II-II.137.4, arg. 3. The objector cites Wisdom 5 to compare arduous wrongs with virtuous acts. Its conclusion requires the assistance needed to depend entirely on comparative difficulty, even across opposed ends. -/
theorem persistent_difficulty_in_an_evil_purpose_does_not_determine_the_assistance_required_to_remain_in_a_good_one
    {A : Type}
    (noFurtherAid : A → Prop)
    (atLeastAsDifficult : A → A → Prop)
    (wicked good : A)
    (comparison : atLeastAsDifficult wicked good)
    (chosenWrong : noFurtherAid wicked)
    (transfer : ∀ a b, atLeastAsDifficult a b → noFurtherAid a → noFurtherAid b) :
    noFurtherAid good := transfer wicked good comparison chosenWrong

/-- II-II.137.4, s. c.. The contrary names persevering in Christ to the end as God’s gift. The earlier treatment of grace separates the initial state from the final effect by the case of someone who received grace but did not continue. -/
theorem augustines_gift_of_final_perseverance_is_distinguished_from_the_grace_already_possessed_in_the_present
    {P : Type}
    (hasGrace continuesToEnd finalPerseverance : P → Prop)
    (person : P)
    (gift : hasGrace person)
    (lapse : ¬ continuesToEnd person)
    (definitionOfFinal : ∀ p, finalPerseverance p → continuesToEnd p) :
    ¬ (∀ p, hasGrace p → finalPerseverance p) := Aquinas.MoralNeedForGrace.present_grace_is_distinct_from_final_perseverance hasGrace continuesToEnd finalPerseverance person gift lapse definitionOfFinal

/-- II-II.137.4, ad 1. Aquinas says the possessor of a habit can choose when to use it. A single later occasion of nonuse refutes the inference that the present habit necessitates use until death. -/
theorem a_habit_inclining_a_person_to_continue_need_not_be_exercised_at_every_later_time
    {P T : Type}
    (hasHabit : P → Prop)
    (exercises : P → T → Prop)
    (person : P)
    (later : T)
    (virtue : hasHabit person)
    (omission : ¬ exercises person later) :
    ¬ (∀ p, hasHabit p → ∀ t, exercises p t) := fun h => omission (h person virtue later)

/-- II-II.137.4, ad 2. Aquinas reads Augustine as distinguishing the ability granted to Adam from the completion granted through Christ to those here called predestined. Given the account of Adam’s lapse and the other case of continuing, the model separates the two gifts without attributing every present possessor of grace the latter. -/
theorem adams_given_ability_and_the_final_perseverance_given_to_the_predestined_are_distinct_augustinian_claims
    {P : Type}
    (able continues : P → Prop)
    (Adam persevering : P)
    (first : able Adam ∧ ¬ continues Adam)
    (second : able persevering ∧ continues persevering) :
    (∃ p, able p ∧ ¬ continues p) ∧ (∃ p, able p ∧ continues p) ∧ Adam ≠ persevering := ⟨⟨Adam,first⟩,⟨persevering,second⟩,fun h => first.2 (h ▸ second.2)⟩

/-- II-II.137.4, ad 3. The reply gives two asymmetries. A person who has done good can still freely turn away. Rising from sin, however, requires divine aid. For the latter claim the earlier proof from renewal and motion gives the needed dependence rather than inferring it from relative difficulty. -/
theorem the_need_for_renewal_in_rising_from_wrong_makes_persistence_in_wrong_an_inadequate_analogy_for_persistence_in_good
    {P : Type}
    (rises lightRestored turnsToGod habitualGift divineMotion : P → Prop)
    (restored : P)
    (returnToGood : rises restored)
    (aspects : ∀ p, rises p → lightRestored p ∧ turnsToGod p)
    (renewal : ∀ p, lightRestored p → habitualGift p)
    (motion : ∀ p, turnsToGod p → divineMotion p) :
    habitualGift restored ∧ divineMotion restored := Aquinas.MoralNeedForGrace.recovery_from_sin_requires_both_renewal_and_motion rises lightRestored turnsToGod habitualGift divineMotion restored returnToGood aspects renewal motion

end Aquinas.ExternalImpedimentsTheMutableWillAndTheGiftOfPerseveranceDisputed
