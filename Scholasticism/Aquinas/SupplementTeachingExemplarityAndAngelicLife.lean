import Scholasticism.Aquinas.SupplementWitnessAndTheEndOfSuffering

import Scholasticism.Aquinas.CharityAndAlms

namespace Aquinas.Supplement

/-- ST Suppl. 96.7, arg. 1 Is teaching an act of virtue?. -/
theorem excluding_teaching_from_all_virtuous_acts_would_exclude_its_special_reward
    (Kind : Type)
    (teaching : Kind)
    (virtuous crowned : Kind → Prop)
    (negative : ¬ virtuous teaching)
    (merit : ∀ k, crowned k → virtuous k)
    : ¬ crowned teaching := fun h => negative (merit _ h)

/-- ST Suppl. 96.7, arg. 2 Learning through study. -/
theorem an_acquired_capacity_would_exclude_merit_only_under_a_rule_transferring_its_origin_to_every_use
    (Kind : Type)
    (teaching : Kind)
    (acquired useNaturalOnly rewarded : Kind → Prop)
    (study : acquired teaching)
    (transfer : ∀ k, acquired k → useNaturalOnly k)
    (boundary : ∀ k, useNaturalOnly k → ¬ rewarded k)
    : ¬ rewarded teaching := boundary _ (transfer _ study)

/-- ST Suppl. 96.7, arg. 3 Teachers’ honor and humility. -/
theorem an_occasion_of_pride_would_exclude_humility_only_if_every_such_occasion_were_accepted
    (honor actualPride humble rewarded : Prop)
    (occasion : honor)
    (bridge : honor → actualPride)
    (incompatible : actualPride → ¬ humble)
    (requirement : rewarded → humble)
    : ¬ rewarded := fun h => incompatible (bridge occasion) (requirement h)

/-- ST Suppl. 96.7, s. c. 1 The gloss on Ephesians. -/
theorem an_increment_beyond_the_common_good_requires_an_additional_respect_of_reward
    (Person : Type)
    (other : Person)
    (common increment : Person → Prop)
    (caseGiven : common other ∧ ¬ increment other)
    : ¬ (∀ p, common p ↔ increment p) := fun h => caseGiven.2 ((h _).mp caseGiven.1)

/-- ST Suppl. 96.7, s. c. 2 The gloss on the vineyard. -/
theorem the_vineyard_gloss_connects_its_promised_benefit_to_the_distinctive_office_of_the_teachers
    (Kind : Type)
    (teaching : Kind)
    (promised special crowned : Kind → Prop)
    (vineyard : promised teaching)
    (reading : ∀ k, promised k → special k)
    (naming : ∀ k, special k → crowned k)
    : crowned teaching := naming _ (reading _ vineyard)

/-- ST Suppl. 96.7, co. Teaching in act and holding an office. -/
theorem lawful_exercise_can_extend_beyond_office_while_office_can_exist_without_exercise
    (Person : Type)
    (teacher officeholder : Person)
    (actualLawful holdsOffice crown : Person → Prop)
    (teaches : actualLawful teacher ∧ ¬ holdsOffice teacher)
    (inactive : holdsOffice officeholder ∧ ¬ actualLawful officeholder)
    (title : ∀ p, crown p ↔ actualLawful p)
    : (∃ p, crown p ∧ ¬ holdsOffice p) ∧ (∃ p, holdsOffice p ∧ ¬ crown p) := ⟨⟨teacher,(title _).mpr teaches.1,teaches.2⟩,⟨officeholder,inactive.1,fun h => inactive.2 ((title _).mp h)⟩⟩

/-- ST Suppl. 96.7, ad 1 Instruction as a work of mercy. -/
theorem teaching_can_be_a_spiritual_work_of_mercy_distinct_from_food_by_the_need_it_relieves
    (Kind : Type)
    (food instruction hunger ignorance : Kind)
    (need : Kind → Kind)
    (mercy : Kind → Prop)
    (body : need food = hunger)
    (soul : need instruction = ignorance)
    (difference : hunger ≠ ignorance)
    (alms : mercy instruction)
    : mercy instruction ∧ food ≠ instruction := ⟨alms,Aquinas.CharityAndAlms.different_remedies_are_distinguished_by_the_needs_they_answer need food instruction hunger ignorance body soul difference⟩

/-- ST Suppl. 96.7, ad 2 The use of what is learned. -/
theorem an_acquired_teaching_ability_can_be_used_in_a_way_formed_by_charity
    (Kind : Type)
    (lesson : Kind)
    (acquired freelyUsed formed meritorious : Kind → Prop)
    (capacity : acquired lesson)
    (useCase : freelyUsed lesson ∧ formed lesson)
    (criterion : ∀ k, freelyUsed k → formed k → meritorious k)
    : ∃ k, acquired k ∧ meritorious k := ⟨lesson,capacity,criterion _ useCase.1 useCase.2⟩

/-- ST Suppl. 96.7, ad 3 Benefit to others and personal acclaim. -/
theorem two_teachers_with_equal_public_honor_can_differ_in_the_end_of_their_teaching
    (Person : Type)
    (one two : Person)
    (honor serves seeksGlory : Person → Prop)
    (offices : honor one ∧ honor two)
    (purposes : serves one ∧ seeksGlory two)
    (incompatible : ∀ p, seeksGlory p → ¬ serves p)
    : (∃ p, honor p ∧ serves p) ∧ (∃ p, honor p ∧ ¬ serves p) := ⟨⟨one,offices.1,purposes.1⟩,⟨two,offices.2,incompatible _ purposes.2⟩⟩

/-- ST Suppl. 96.8, arg. 1 Three works in their exemplar. -/
theorem attributing_three_distinctive_works_to_christ_would_confer_their_crown_if_the_title_followed_without_qualification
    (Person : Type)
    (christ : Person)
    (virgin martyr teacher crown : Person → Prop)
    (works : virgin christ ∧ martyr christ ∧ teacher christ)
    (allocation : ∀ p, virgin p → martyr p → teacher p → crown p)
    : crown christ := allocation _ works.1 works.2.1 works.2.2

/-- ST Suppl. 96.8, arg. 2 The scope of a perfection term. -/
theorem supreme_human_excellence_yields_the_diminutive_title_only_if_the_title_itself_is_a_perfection_without_qualification
    (Kind : Type)
    (crown : Kind)
    (unqualified inChrist : Kind → Prop)
    (classification : unqualified crown)
    (fullness : ∀ k, unqualified k → inChrist k)
    : inChrist crown := fullness _ classification

/-- ST Suppl. 96.8, arg. 3 Cyprian’s image of God. -/
theorem an_exemplar_transfers_every_title_of_its_image_only_with_a_univocal_predication_rule
    (Kind : Type)
    (image exemplar : Kind)
    (resembles : Kind → Kind → Prop)
    (titled : Kind → Prop)
    (form : resembles image exemplar)
    (title : titled image)
    (transfer : ∀ x y, resembles x y → titled x → titled y)
    : titled exemplar := transfer _ _ form title

/-- ST Suppl. 96.8, s. c. 1 The exemplar and its imitator. -/
theorem an_irreflexive_relation_of_imitating_christ_excludes_christ_from_the_class_defined_by_it
    (Person : Type)
    (christ : Person)
    (imitates : Person → Person → Prop)
    (crowned : Person → Prop)
    (irreflexive : ∀ p, ¬ imitates p p)
    (requiresImitation : ∀ p, crowned p → imitates p christ)
    : ¬ crowned christ := fun h => irreflexive _ (requiresImitation _ h)

/-- ST Suppl. 96.8, s. c. 2 The temporal contrary. -/
theorem unchanging_reward_and_absence_of_a_contest_at_conception_would_exclude_a_later_new_title
    (atFirst later contestAtFirst : Prop)
    (unvarying : later → atFirst)
    (basis : atFirst → contestAtFirst)
    (beginning : ¬ contestAtFirst)
    : ¬ later := fun h => beginning (basis (unvarying h))

/-- ST Suppl. 96.8, co. Participation and the source of victory. -/
theorem a_source_of_participated_victory_can_ground_every_imitators_title_without_receiving_that_title
    (Person : Type)
    (christ other : Person)
    (fromChrist capped : Person → Prop)
    (source : ¬ fromChrist christ)
    (image : fromChrist other)
    (title : ∀ p, capped p ↔ fromChrist p)
    : ¬ capped christ ∧ capped other := ⟨fun h => source ((title _).mp h),(title _).mpr image⟩

/-- ST Suppl. 96.8, ad 1 Relative magnitude of an added good. -/
theorem possessing_the_three_sorts_of_work_does_not_entail_the_relative_prominence_required_of_the_added_title
    (hasWorks notable title : Prop)
    (deeds : hasWorks)
    (comparison : ¬ notable)
    (condition : title → notable)
    : hasWorks ∧ ¬ title := ⟨deeds,fun h => comparison (condition h)⟩

/-- ST Suppl. 96.8, ad 2 The diminutive title. -/
theorem plenitude_and_the_participated_mode_have_different_predicates
    (Person : Type)
    (christ : Person)
    (perfect participation aureole : Person → Prop)
    (full : perfect christ ∧ ¬ participation christ)
    (diminutive : ∀ p, aureole p → participation p)
    : ¬ (∀ p, perfect p → aureole p) := fun h => full.2 (diminutive _ (h _ full.1))

/-- ST Suppl. 96.8, ad 3 Analogy of incorruption. -/
theorem likeness_in_incorruption_does_not_force_an_identical_mode_of_possession
    (Kind : Type)
    (god human : Kind)
    (incorrupt : Kind → Prop)
    (mode : Kind → Nat)
    (common : incorrupt god ∧ incorrupt human)
    (difference : mode god ≠ mode human)
    : ¬ (∀ x y, incorrupt x → incorrupt y → mode x = mode y) := fun h => difference (h _ _ common.1 common.2)

/-- ST Suppl. 96.9, arg. 1 The angelic portion. -/
theorem calling_human_virginity_angelic_would_transfer_its_reward_only_if_the_likeness_preserved_the_meritorious_ground
    (Kind : Type)
    (virgin angel : Kind)
    (resembles : Kind → Kind → Prop)
    (crowned : Kind → Prop)
    (name : resembles virgin angel)
    (title : crowned virgin)
    (transfer : ∀ x y, resembles x y → crowned x → crowned y)
    : crowned angel := transfer _ _ name title

/-- ST Suppl. 96.9, arg. 2 An incorrupt spirit. -/
theorem the_ordering_of_spiritual_and_bodily_incorruption_transfers_a_special_title_only_under_a_monotonicity_premise
    (bodily spiritual : Nat)
    (titled : Nat → Prop)
    (higher : bodily < spiritual)
    (humanCase : titled bodily)
    (transfer : ∀ x y, x < y → titled x → titled y)
    : titled spiritual := transfer _ _ higher humanCase

/-- ST Suppl. 96.9, arg. 3 The Dionysian account of instruction. -/
theorem the_angelic_teaching_argument_treats_illumination_as_qualifying_instruction
    (Kind : Type)
    (illumination : Kind)
    (teaches eligible : Kind → Prop)
    (office : teaches illumination)
    (extension : ∀ k, teaches k → eligible k)
    : eligible illumination := extension _ office

/-- ST Suppl. 96.9, s. c. 1 2 Timothy on the contest. -/
theorem if_the_title_requires_a_contest_then_the_absence_of_such_a_contest_excludes_it
    (Person : Type)
    (angel : Person)
    (contest crowned : Person → Prop)
    (angelicState : ¬ contest angel)
    (apostle : ∀ p, crowned p → contest p)
    : ¬ crowned angel := fun h => angelicState (apostle _ h)

/-- ST Suppl. 96.9, s. c. 2 Exterior exercise. -/
theorem an_incorporeal_agent_cannot_fulfill_a_condition_that_requires_an_embodied_exercise
    (Person : Type)
    (angel : Person)
    (embodied exercise crown : Person → Prop)
    (incorporeal : ¬ embodied angel)
    (exterior : ∀ p, exercise p → embodied p)
    (condition : ∀ p, crown p → exercise p)
    : ¬ crown angel := fun h => incorporeal (exterior _ (condition _ h))

/-- ST Suppl. 96.9, co. What constitutes an exceptional merit. -/
theorem natural_endowment_common_office_and_reward_are_three_reasons_an_angelic_act_can_lack_the_human_title
    (Kind : Type)
    (naturalTo commonOffice alreadyReward exceptional : Kind → Prop)
    (division : ∀ k, naturalTo k ∨ commonOffice k ∨ alreadyReward k)
    (naturalCase : ∀ k, naturalTo k → ¬ exceptional k)
    (officeCase : ∀ k, commonOffice k → ¬ exceptional k)
    (rewardCase : ∀ k, alreadyReward k → ¬ exceptional k)
    : ∀ k, ¬ exceptional k := fun k => (division k).elim (naturalCase _) (fun h => h.elim (officeCase _) (rewardCase _))

/-- ST Suppl. 96.9, ad 1 The limit of the angelic likeness. -/
theorem naturally_lacking_a_capacity_and_freely_refraining_from_its_exercise_are_distinct
    (Person : Type)
    (angel human : Person)
    (abstains capable : Person → Prop)
    (angelCase : abstains angel ∧ ¬ capable angel)
    (humanCase : abstains human ∧ capable human)
    : ¬ (∀ x y, abstains x → abstains y → (capable x ↔ capable y)) := fun h => angelCase.2 ((h _ _ angelCase.1 humanCase.1).mpr humanCase.2)

/-- ST Suppl. 96.9, ad 2 The scope of spiritual incorruption. -/
theorem no_restoration_after_a_fall_makes_continuing_fidelity_necessary_for_final_angelic_good
    (Person : Type)
    (falls restored reachesEnd : Person → Prop)
    (need : ∀ p, reachesEnd p → falls p → restored p)
    (irreparable : ∀ p, falls p → ¬ restored p)
    : ∀ p, reachesEnd p → ¬ falls p := fun p h f => irreparable _ f (need _ h f)

/-- ST Suppl. 96.9, ad 3 Instruction as a work of glory. -/
theorem an_operation_common_to_glorified_angels_can_instruct_humans_without_being_a_new_merit_for_the_agent
    (Kind : Type)
    (illumination : Kind)
    (teaches commonGlory newMerit : Kind → Prop)
    (office : teaches illumination ∧ commonGlory illumination)
    (completed : ∀ k, commonGlory k → ¬ newMerit k)
    : ∃ k, teaches k ∧ ¬ newMerit k := ⟨illumination,office.1,completed _ office.2⟩

end Aquinas.Supplement
