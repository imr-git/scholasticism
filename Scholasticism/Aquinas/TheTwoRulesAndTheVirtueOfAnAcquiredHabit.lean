import Scholasticism.Aquinas.MoralVirtueOrigins
import Scholasticism.Lombard.ObjectMotiveAndVoluntarinessArguments

namespace Aquinas.TheTwoRulesAndTheVirtueOfAnAcquiredHabit

/-- Human reason regulates some goods; divine law also regulates those
goods and reaches further. A humanly acquired instance and a virtue
above human reason can therefore be instantiated together. -/
theorem inclusion_of_the_human_rule_in_divine_law_does_not_make_all_virtues_acquirable_by_practice
    {H : Type} (acquired human divine : H → Prop) (civic infused : H)
    (ordinary : acquired civic) (humanRule : ∀ h, acquired h → human h) (included : ∀ h, human h → divine h)
    (higher : divine infused ∧ ¬ human infused) :
    (acquired civic ∧ divine civic) ∧ (divine infused ∧ ¬ acquired infused) ∧ ¬ (∀ h, divine h → human h) := by
  have beyond := MoralVirtueOrigins.practice_cannot_exceed_the_measure_of_its_principle
    acquired human divine infused higher.1 higher.2 humanRule
  exact ⟨⟨ordinary,included _ (humanRule _ ordinary)⟩,beyond,fun all => higher.2 (all _ higher.1)⟩

/-- Lombard's comparison of useful relief and the intention required for
merit supplies a test of the scope of the gloss on Romans 14:23. -/
theorem useful_relief_without_the_required_intention_tests_the_extension_of_the_gloss_to_ordinary_good
    {A : Type} (gift : A) (meetsNeed useful directed merits : A → Prop)
    (neighbor : meetsNeed gift) (service : ∀ a, meetsNeed a → useful a)
    (lack : ¬ directed gift) (ruleOfMerit : ∀ a, merits a → directed a) :
    (useful gift ∧ ¬ merits gift) ∧ ¬ (∀ a, useful a → merits a) := by
  obtain ⟨benefit,limit⟩ := Lombard.a_useful_work_without_the_required_intention_is_not_thereby_meritorious
    gift meetsNeed useful directed merits neighbor service lack ruleOfMerit
  exact ⟨⟨benefit,fun m => lack (ruleOfMerit _ m)⟩,limit⟩

/-- Losing the grace of a perfect infused virtue and retaining an
acquired habit are compatible descriptions of a person after one contrary act. -/
theorem one_contrary_act_can_leave_an_acquired_habit_in_place_while_excluding_perfected_infused_virtue
    {P : Type} (acquired singleFault infused : P → Prop) (p : P) (retained : acquired p)
    (lapse : singleFault p) (incompatible : ∀ x, infused x → ¬ singleFault x) :
    (singleFault p ∧ acquired p ∧ ¬ infused p) ∧ ¬ (∀ x, singleFault x → ¬ acquired x) :=
  ⟨⟨lapse,retained,fun good => incompatible _ good lapse⟩,fun all => all p lapse retained⟩

/-- The possibilities of doing right on most occasions and of a particular
lapse are jointly witnessed. This contrasts with a guarantee covering all occasions. -/
theorem generally_avoiding_the_wrong_is_distinct_from_avoiding_it_on_every_occasion :
    let avoids : Nat → Prop := fun n => n ≠ 1
    (avoids 0 ∧ avoids 2 ∧ ∀ n, 1 < n → avoids n) ∧ ¬ (∀ n, avoids n) := by
  dsimp
  exact ⟨⟨by decide,by decide,fun n later eq => Nat.lt_irrefl 1 (eq ▸ later)⟩, fun all => all 1 rfl⟩

/-- The force behind the habituating act may derive from a principle
that outranks the completed habit. Inferiority of the isolated act gives
no comparison between the effect and its adequate source. -/
theorem a_higher_principle_can_supply_the_causal_power_of_an_act_preceding_virtue
    (firstPrinciple immatureAct completed : Nat) (seed : completed ≤ firstPrinciple)
    (incomplete : immatureAct < completed) :
    (immatureAct < completed ∧ completed ≤ firstPrinciple) ∧ ¬ firstPrinciple ≤ immatureAct :=
  ⟨⟨incomplete,seed⟩,Nat.not_le_of_lt (Nat.lt_of_lt_of_le incomplete seed)⟩

/-- The inference from vicious to virtuous habituation requires a
comparison of the good's and evil's efficacy for habit formation. -/
theorem the_comparison_of_good_and_bad_acts_requires_a_premise_about_the_power_to_form_a_habit
    (evilPower goodPower threshold : Nat) (successful : threshold ≤ evilPower)
    (moreEffective : evilPower ≤ goodPower) :
    threshold ≤ goodPower ∧ ¬ goodPower < threshold :=
  ⟨Nat.le_trans successful moreEffective,Nat.not_lt_of_ge (Nat.le_trans successful moreEffective)⟩

end Aquinas.TheTwoRulesAndTheVirtueOfAnAcquiredHabit
