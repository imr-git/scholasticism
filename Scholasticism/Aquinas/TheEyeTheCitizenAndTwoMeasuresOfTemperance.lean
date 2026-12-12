import Scholasticism.Aquinas.MoralVirtueOrigins
import Scholasticism.Aquinas.MoralHabitDistinctions

namespace Aquinas.TheEyeTheCitizenAndTwoMeasuresOfTemperance

/-- The same sensible matter enters both acts of temperance; a different
proximate measure of that matter distinguishes the formal object. -/
theorem two_temperances_can_govern_the_same_food_while_the_rule_of_the_proper_act_distinguishes_their_species
    {H R S F : Type} (food : H → F) (ruleOf : H → R) (kind : H → S) (acquired infused : H)
    (same : food acquired = food infused) (different : ruleOf acquired ≠ ruleOf infused)
    (measure : ∀ x y, kind x = kind y → ruleOf x = ruleOf y) :
    (food acquired = food infused ∧ kind acquired ≠ kind infused) ∧
    ¬ (∀ x y, food x = food y → kind x = kind y) := by
  have split := MoralVirtueOrigins.different_rules_specify_two_temperances ruleOf kind acquired infused different measure
  exact ⟨⟨same,split⟩,fun all => split (all acquired infused same)⟩

/-- Human and equine health, and citizens fitted to different constitutions,
instantiate the same second comparison: a disposition is specified by
the subject or order to which its good condition is proportioned. -/
theorem two_good_dispositions_ordered_to_formally_different_standards_can_belong_to_different_species
    {H S R : Type} (kind : H → S) (mark : S → R) (standard : H → R) (first second : H)
    (specific : ∀ h, standard h = mark (kind h)) (different : standard first ≠ standard second) :
    kind first ≠ kind second ∧ first ≠ second := by
  have split := MoralHabitDistinctions.formal_object_distinguishes_habits kind mark standard first second specific different
  exact ⟨split,fun eq => split (congrArg kind eq)⟩

/-- A production history may differ while the operative type remains the
same. The healed eye and the naturally formed eye both serve sight. -/
theorem an_eye_restored_to_sight_can_share_its_species_with_a_naturally_formed_eye_despite_different_production
    {E F K C : Type} (act : E → F) (species : E → K) (maker : E → C) (restored ordinary : E)
    (vision : act restored = act ordinary) (rule : ∀ x y, act x = act y → species x = species y)
    (history : maker restored ≠ maker ordinary) :
    (species restored = species ordinary ∧ maker restored ≠ maker ordinary) ∧
    ¬ (∀ x y, maker x ≠ maker y → species x ≠ species y) := by
  have same := rule _ _ vision
  exact ⟨⟨same,history⟩,fun all => all restored ordinary history same⟩

/-- The counterauthority takes divine infusion as part of a specific
definition. Its inference requires that the predicate in that definition
be invariant under identity of species. -/
theorem a_difference_named_in_a_specific_definition_differs_from_a_bare_difference_of_efficient_cause
    {H S : Type} (kind : H → S) (inDefinition : H → Prop) (gift acquired : H)
    (given : inDefinition gift) (trained : ¬ inDefinition acquired)
    (essential : ∀ x y, kind x = kind y → (inDefinition x ↔ inDefinition y)) :
    kind gift ≠ kind acquired ∧ ¬ (∀ x, inDefinition x) :=
  ⟨fun eq => trained ((essential _ _ eq).1 given),fun all => trained (all acquired)⟩

/-- Aquinas allows the counterfactual production by God of an acquired-
type habit. The actual case as described differs in rule, whereas the
counterfactual preserves the operative type. -/
theorem a_miraculously_given_acquired_type_and_an_infused_virtue_can_answer_to_different_rules
    {H R S : Type} (ruleOf : H → R) (kind : H → S) (given trained infused : H)
    (sameType : kind given = kind trained) (different : ruleOf trained ≠ ruleOf infused)
    (criterion : ∀ x y, kind x = kind y → ruleOf x = ruleOf y) :
    kind given = kind trained ∧ kind given ≠ kind infused ∧ ruleOf given ≠ ruleOf infused := by
  have split := MoralVirtueOrigins.different_rules_specify_two_temperances ruleOf kind trained infused different criterion
  exact ⟨sameType,fun eq => split (sameType.symm.trans eq),
    fun eq => different ((criterion _ _ sameType).symm.trans eq)⟩

end Aquinas.TheEyeTheCitizenAndTwoMeasuresOfTemperance
