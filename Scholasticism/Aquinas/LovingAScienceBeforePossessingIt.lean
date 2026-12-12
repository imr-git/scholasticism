import Scholasticism.Aquinas.MoralLoveCauses
import Scholasticism.Aquinas.ThreeWaysOfLovingAGood

namespace Aquinas.LovingAScienceBeforePossessingIt

/-- I-II.27.2 co., s.c. If elicited love occurs, denying all apprehension
would contradict the earlier result about love of the unknown. The common
condition allows a visual presentation and an intellectual one. -/
theorem both_seeing_and_contemplating_can_present_the_good_to_an_elicited_love
    {P G : Type} (loves presented apprehends : P → G → Prop)
    (s : P) (visible intelligible : G)
    (object : ∀ x y, loves x y → presented x y)
    (presentation : ∀ x y, presented x y → apprehends x y)
    (sensible : loves s visible) (spiritual : loves s intelligible) :
    apprehends s visible ∧ apprehends s intelligible := by
  have requirement (g : G) (h : loves s g) : apprehends s g :=
    Classical.byContradiction fun unknown =>
      Aquinas.MoralLoveCauses.knowledge_required_for_elicited_love
        loves presented apprehends s g object presentation unknown h
  exact ⟨requirement _ sensible, requirement _ spiritual⟩

inductive Acquaintance where
  | generalAccount | knownEffect | testimonyOfPraise
  deriving DecidableEq

/-- I-II.27.2 arg. 1 and ad 1. Acquaintance by any of the three routes
can start inquiry without already conferring possession of the science. -/
theorem any_of_the_three_initial_routes_to_a_science_can_leave_the_inquirer_without_mastery
    {Discipline : Type} (rhetoric : Discipline) (route : Acquaintance)
    (encounters : Acquaintance → Discipline → Prop) (someKnowledge mastery possesses : Discipline → Prop)
    (start : encounters route rhetoric) (bridge : ∀ r d, encounters r d → someKnowledge d)
    (stillLearning : ¬ mastery rhetoric) (possession : ∀ d, possesses d ↔ mastery d) :
    (someKnowledge rhetoric ∧ ¬ possesses rhetoric) ∧ ¬ (∀ d, someKnowledge d → possesses d) := by
  have partialKnowledge := bridge route rhetoric start
  have lacks := fun h => stillLearning ((possession rhetoric).mp h)
  exact ⟨⟨partialKnowledge, lacks⟩, fun all => lacks (all rhetoric partialKnowledge)⟩

/-- I-II.27.2 ad 2. The will can be directed to the very discipline
whose purpose the student knows, while one of its powers is still unknown.
This is a counterinstance to inferring exhaustive cognition from full love. -/
theorem loving_the_discipline_itself_can_precede_an_account_of_each_of_its_powers
    {Feature : Type} (persuasion technique : Feature) (knows belongs : Feature → Prop)
    (lovesDiscipline : Prop) (love : lovesDiscipline)
    (endKnown : knows persuasion ∧ belongs persuasion)
    (gap : belongs technique ∧ ¬ knows technique) :
    (lovesDiscipline ∧ ∃ f, belongs f ∧ knows f) ∧
    (¬ (∀ f, belongs f → knows f) ∧ persuasion ≠ technique) := by
  exact ⟨⟨love, persuasion, endKnown.2, endKnown.1⟩,
    fun all => gap.2 (all technique gap.1), fun h => gap.2 (h ▸ endKnown.1)⟩

/-- I-II.27.2 arg. 2 and ad 2. In this life a person can love God
himself on the basis of mediated knowledge. Distinguish the direct
terminus of the love from the mode in which its object is known. -/
theorem loving_god_himself_on_mediated_knowledge_does_not_entail_vision_of_his_essence
    {P G : Type} (pilgrim : P) (god : G) (loves knowsByEffects seesEssence : P → G → Prop)
    (devotion : loves pilgrim god) (byEffects : knowsByEffects pilgrim god)
    (limit : ¬ seesEssence pilgrim god) :
    (∃ g, loves pilgrim g ∧ knowsByEffects pilgrim g ∧ ¬ seesEssence pilgrim g) ∧
    ¬ (∀ p g, loves p g → seesEssence p g) := by
  exact ⟨⟨god, devotion, byEffects, limit⟩, fun all => limit (all pilgrim god devotion)⟩

/-- I-II.27.2 arg. 3, ad 3. The natural case still has an apprehending
source. The ordering knowledge and the inclination can have distinct subjects. -/
theorem a_natural_love_can_depend_on_knowledge_in_another_subject
    {Being End : Type} (body author : Being) (e : End)
    (fits knows naturallyLoves : Being → End → Prop) (vegetative : Being → Prop)
    (apt : fits body e) (order : ∀ b g, fits b g → knows author g)
    (proportion : ∀ b g, fits b g → naturallyLoves b g)
    (insensible : ¬ knows body e) (inanimate : ¬ vegetative body) :
    naturallyLoves body e ∧ (∃ b, b ≠ body ∧ knows b e) ∧
    ¬ (∀ b g, naturallyLoves b g → knows b g) := by
  have result := Aquinas.ThreeWaysOfLovingAGood.an_inanimate_inclination_can_have_a_known_end_without_knowledge_in_the_inclined_thing
    body author e fits knows naturallyLoves vegetative apt order proportion insensible inanimate
  exact ⟨result.1.1, ⟨author, Ne.symm result.2.2, result.1.2.1⟩, fun all => insensible (all body e result.1.1)⟩

/-- A finite case realizes the distinction. The student knows the end
of rhetoric and has still to learn a technique belonging to the art. -/
inductive Feature where
  | persuasion | enthymeme
  deriving DecidableEq

theorem knowledge_of_rhetorics_end_leaves_a_particular_technique_to_be_learned :
    let knows := fun f : Feature => f = .persuasion
    let belongs := fun _ : Feature => True
    (∃ f, belongs f ∧ knows f) ∧ ¬ (∀ f, belongs f → knows f) := by
  refine ⟨⟨.persuasion, trivial, rfl⟩, ?_⟩
  intro all
  have impossible := all .enthymeme trivial
  contradiction

end Aquinas.LovingAScienceBeforePossessingIt
