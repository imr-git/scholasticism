import Scholasticism.Aquinas.ActionForAnEnd
import Scholasticism.Aquinas.MoralVoluntary

namespace Aquinas.OriginsOfVoluntaryMotion

/-- I–II.6.1 arg. 1 and ad 1. Priority is indexed by the order of motion. -/
theorem external_priority_in_one_order_leaves_an_internal_first_in_another {Order Source : Type}
    (appetitive presentation : Order)
    (object appetite : Source)
    (prior : Order → Source → Source → Prop)
    (firstWithin : ∀ s, ¬ prior appetitive s appetite)
    (presentationFirst : prior presentation object appetite) :
    (¬ ∀ k s, ¬ prior k s appetite) ∧ appetitive ≠ presentation := by
  refine ⟨fun absolute => absolute presentation object presentationFirst, ?_⟩
  intro same
  exact firstWithin object (same ▸ presentationFirst)

/-- I–II.6.1 arg. 2 and ad 2. External change reaches appetite through a perceived object or through a bodily organ. -/
theorem presentation_and_bodily_change_can_precede_appetitive_motion_by_distinct_routes {Stage : Type}
    (approach heat sense organ appetite : Stage)
    (leads : Stage → Stage → Prop)
    (visible : leads approach sense)
    (perception : leads sense appetite)
    (temperature : leads heat organ)
    (alteration : leads organ appetite)
    (distinct : sense ≠ organ) :
    (∃ x y, x ≠ y ∧ leads approach x ∧ leads x appetite ∧ leads heat y ∧ leads y appetite) := by
  exact ⟨sense, organ, distinct, visible, perception, temperature, alteration⟩

/-- I–II.6.1 arg. 3 and ad 3. The scriptural dependence and the proximate source are predicated of the same human act. -/
theorem first_causation_and_known_internal_motion_have_a_common_instance {Act Good : Type}
    (a : Act)
    (human internal movedByGod : Act → Prop)
    (aims knows : Act → Good → Prop)
    (instanceA : human a)
    (dependence : ∀ x, human x → movedByGod x)
    (origin : ∀ x, human x → internal x)
    (endGiven : ∀ x, human x → ∃ g, aims x g)
    (apprehended : ∀ x g, aims x g → knows x g) :
    (∃ x, movedByGod x ∧ internal x ∧ ∃ g, aims x g ∧ knows x g) ∧ ¬ (∀ x, movedByGod x → ¬ internal x) := by
  obtain ⟨within, witness⟩ := Aquinas.MoralVoluntary.known_end_and_internal_origin human internal aims knows a origin endGiven apprehended instanceA
  exact ⟨⟨a, dependence a instanceA, within, witness⟩, fun exclusive => exclusive a (dependence a instanceA) within⟩

/-- I–II.6.1 s.c. Damascene’s description has existential force when an instance of rational operation is supplied. -/
theorem rational_operation_supplies_a_witness_to_voluntary_action {Act : Type}
    (a : Act)
    (human rational voluntary : Act → Prop)
    (act : human a)
    (proper : ∀ x, human x → rational x)
    (damascene : ∀ x, rational x → voluntary x) :
    ∃ x, human x ∧ voluntary x := by
  exact ⟨a, act, damascene a (proper a act)⟩

/-- I–II.6.1 co. The natural principle in the moving subject can execute a direction received from another. -/
theorem direction_to_an_end_and_internal_motion_can_belong_to_a_subject_unaware_of_the_end {Good Mover : Type}
    (director subject : Mover)
    (endOfMotion : Good)
    (orders : Mover → Mover → Good → Prop)
    (aims knows : Mover → Good → Prop)
    (internal : Mover → Prop)
    (command : orders director subject endOfMotion)
    (execution : ∀ a b g, orders a b g → aims b g)
    (unaware : ¬ knows subject endOfMotion)
    (natural : internal subject) :
    internal subject ∧ aims subject endOfMotion ∧ ¬ knows subject endOfMotion ∧ ¬ (∀ a g, aims a g → knows a g) := by
  obtain ⟨aim, counter⟩ := Aquinas.ActionForAnEnd.receiving_direction_to_an_end_can_leave_the_directors_end_unknown director subject endOfMotion orders aims knows command execution unaware
  exact ⟨natural, aim, unaware, counter⟩

/-- I–II.6.2 arg. 1 and ad 1. The particular good can be sought through cognition without the universal object of will. -/
theorem a_sensed_particular_can_move_an_animal_without_rational_will {Agent Good : Type}
    (animal : Agent)
    (g : Good)
    (apprehends seeks : Agent → Good → Prop)
    (universal hasWill internal : Agent → Prop)
    (senses : apprehends animal g)
    (pursues : seeks animal g)
    (particular : ¬ universal animal)
    (scope : ∀ a, hasWill a → universal a)
    (origin : internal animal) :
    (internal animal ∧ ∃ x, apprehends animal x ∧ seeks animal x) ∧ ¬ hasWill animal := by
  obtain ⟨sensitive, noWill⟩ := Aquinas.ActionForAnEnd.apprehending_a_particular_good_suffices_for_sense_without_giving_rational_will animal g apprehends seeks universal hasWill senses pursues particular scope
  exact ⟨⟨origin, sensitive⟩, noWill⟩

/-- I–II.6.2 arg. 2, co. and ad 2. An animal can start toward a sensed object without deliberative mastery over pursuit and restraint. -/
theorem the_mastery_of_opposed_courses_requires_deliberation {Agent : Type}
    (agent : Agent)
    (senses moves deliberates master : Agent → Prop)
    (perceived : senses agent)
    (prompt : ∀ a, senses a → moves a)
    (mastery : ∀ a, master a → deliberates a)
    (instinctive : ¬ deliberates agent) :
    moves agent ∧ ¬ master agent ∧ ¬ (∀ a, moves a → master a) := by
  have noMaster : ¬ master agent := fun m => instinctive (mastery agent m)
  exact ⟨prompt agent perceived, noMaster, fun all => noMaster (all agent (prompt agent perceived))⟩

/-- I–II.6.2 co. Perfect knowledge adds the character of an end and the order of means to the apprehended object. -/
theorem apprehension_of_an_end_does_not_yet_supply_a_judgment_of_proportion {Agent Object : Type}
    (agent : Agent)
    (food step : Object)
    (apprehends understandsAsEnd : Agent → Object → Prop)
    (compares : Agent → Object → Object → Prop)
    (senses : apprehends agent food)
    (uncompared : ¬ compares agent step food) :
    apprehends agent food ∧ ¬ (apprehends agent food ∧ understandsAsEnd agent food ∧ compares agent step food) := by
  exact ⟨senses, fun perfect => uncompared perfect.2.2⟩

/-- I–II.6.2 arg. 3, s.c. and ad 3. In an animal that shares in voluntary action moral assessment would require the missing perfection. -/
theorem participation_in_the_voluntary_does_not_alone_ground_praise_or_blame {Agent : Type}
    (animal child : Agent)
    (participates perfect praise blame : Agent → Prop)
    (aristotleAnimal : participates animal)
    (aristotleChild : participates child)
    (imperfect : ¬ perfect animal)
    (praiseRule : ∀ a, praise a → perfect a)
    (blameRule : ∀ a, blame a → perfect a) :
    participates child ∧ participates animal ∧ ¬ (praise animal ∨ blame animal) := by
  refine ⟨aristotleChild, aristotleAnimal, ?_⟩
  intro h
  rcases h with praised | blamed
  · exact imperfect (praiseRule animal praised)
  · exact imperfect (blameRule animal blamed)

/-- I–II.6.1 arg. 2. The argument from the Physics reaches the objection’s conclusion if temporal precedence excludes a proximate intrinsic source. -/
theorem the_objection_from_novel_motion_requires_an_exclusion_between_two_kinds_of_origin {Act : Type}
    (human novel preceded internal voluntary : Act → Prop)
    (temporal : ∀ a, human a → novel a)
    (physical : ∀ a, novel a → preceded a)
    (exclusivity : ∀ a, preceded a → ¬ internal a)
    (definitionV : ∀ a, voluntary a → internal a) :
    ∀ a, human a → ¬ voluntary a := by
  exact fun a h v => exclusivity a (physical a (temporal a h)) (definitionV a v)

/-- I–II.6.2 arg. 1. Inferring the absence of every voluntary act from the absence of rational will requires the univocal naming rule. -/
theorem the_objection_from_rational_will_requires_univocal_denominative_predication {Agent : Type}
    (animal : Agent)
    (rational will voluntary : Agent → Prop)
    (brute : ¬ rational animal)
    (faculty : ∀ a, will a → rational a)
    (univocal : ∀ a, voluntary a → will a) :
    ¬ will animal ∧ ¬ voluntary animal := by
  exact ⟨fun w => brute (faculty animal w), fun v => brute (faculty animal (univocal animal v))⟩

end Aquinas.OriginsOfVoluntaryMotion
