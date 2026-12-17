import Scholasticism.Aquinas.MoralVirtueMean
import Scholasticism.Aquinas.PrudenceInAction

namespace Aquinas.TheTruthOfJudgmentAndTheTwoOfficesOfPrudence

/-- A two-valued reconstruction of the speculative judgment about a
fixed state of affairs. Every disagreement is either a false affirmation
or a false negation. The fact, not a further habit, fixes the verdict. -/
theorem a_false_speculative_judgment_is_either_a_false_affirmation_or_a_false_negation
    (fact judgment : Bool) :
    judgment ≠ fact ↔ (judgment = true ∧ fact = false) ∨ (judgment = false ∧ fact = true) := by
  cases fact <;> cases judgment <;> decide

/-- A measure need not be another virtue. If the thing is the immediate
standard and the only such standard in this comparison, the demand
for an intellectual virtue at each step already fails at the first step. -/
theorem an_object_that_measures_a_judgment_can_end_the_proposed_regress_of_virtues
    {A : Type} (measures : A → A → Prop) (virtue : A → Prop) (thing judgment : A)
    (object : measures thing judgment) (external : ¬ virtue thing)
    (immediate : ∀ x, measures x judgment → x = thing) :
    (∃ x, measures x judgment) ∧ ¬ (∃ v, virtue v ∧ measures v judgment) := by
  refine ⟨⟨thing, object⟩, ?_⟩
  rintro ⟨v, isVirtue, standard⟩
  exact external ((immediate v standard) ▸ isVirtue)

/-- The moral response to prudent judgment and the truth of prudent
judgment have distinct directions. An appetite can follow an erroneous
judgment just as closely as a true one. -/
theorem practical_judgment_can_measure_appetite_while_it_is_itself_measured_by_the_thing
    {D : Type} (object judgment appetite mistaken followsMistake : D)
    (trueJudgment : judgment = object) (rightResponse : appetite = judgment)
    (error : mistaken ≠ object) (conformity : followsMistake = mistaken) :
    appetite = object ∧ followsMistake ≠ object ∧
    ¬ (∀ j a : D, a = j → a = object) := by
  have fits := MoralVirtueMean.the_same_rule_measures_reason_and_appetite_differently
    object judgment appetite trueJudgment rightResponse
  exact ⟨fits, fun eq => error (conformity.symm.trans eq),
    fun all => error (conformity.symm.trans (all mistaken followsMistake conformity))⟩

/-- The counterauthority appeals to art. A single admitted art with a
mean refutes a universal exclusion. The extension to every intellectual
virtue still requires the response about truth. -/
theorem art_is_a_counterinstance_to_a_universal_denial_of_a_mean_in_intellectual_virtue
    {H : Type} (intellectual hasMean : H → Prop) (art : H)
    (classification : intellectual art) (rule : hasMean art) :
    (∃ h, intellectual h ∧ hasMean h) ∧ ¬ (∀ h, intellectual h → ¬ hasMean h) :=
  ⟨⟨art,classification,rule⟩,fun none => none art classification rule⟩

/-- One mind can grasp both opposed concepts. Against a fixed fact,
affirming and denying the predicate cannot both be true. This distinguishes
joint representation of the objects from the truth of the two judgments. -/
theorem jointly_understood_contraries_do_not_make_opposed_judgments_jointly_true
    {C : Type} (grasped : C → Prop) (positive contrary : C)
    (both : grasped positive ∧ grasped contrary) (fact : Bool) :
    (grasped positive ∧ grasped contrary) ∧
    ¬ (true = fact ∧ false = fact) ∧ (true = fact ∨ false = fact) := by
  cases fact <;> exact ⟨both,by decide,by decide⟩

/-- The practical agent's choice joins a correct assessment of means to
a rightly desired end. A true assessment of suitability for a bad end
shows why accuracy about that relationship is insufficient. -/
theorem correctly_judging_what_serves_a_corrupt_end_does_not_supply_agreement_with_right_desire
    {A G : Type} (suited judgedSuited : A → G → Prop) (goodEnd : G → Prop)
    (prudent : A → G → Prop) (act : A) (goal : G)
    (accurate : judgedSuited act goal ↔ suited act goal) (fits : suited act goal)
    (wrong : ¬ goodEnd goal) (aim : ∀ a g, prudent a g → goodEnd g) :
    (judgedSuited act goal ∧ suited act goal) ∧ ¬ prudent act goal ∧
    ¬ (∀ a g, judgedSuited a g → suited a g → prudent a g) := by
  have test := PrudenceInAction.skill_in_choosing_means_to_a_bad_end_is_not_complete_prudence
    suited goodEnd prudent act goal fits wrong aim
  exact ⟨⟨accurate.2 test.1,test.1⟩,test.2,fun universal => test.2 (universal act goal (accurate.2 fits) fits)⟩

end Aquinas.TheTruthOfJudgmentAndTheTwoOfficesOfPrudence
