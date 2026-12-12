import Scholasticism.Aquinas.MoralHabitDistinctions
import Scholasticism.Aquinas.MoralTheologicalVirtues
import Scholasticism.Aquinas.MoralVirtueConnection

namespace Aquinas.OneDivineObjectKnownUnderTwoAspects

/-- Even within one human faculty, the formal criterion can distinguish
the acquired and the theological habit. -/
theorem the_same_faculty_can_be_perfected_by_two_specifically_distinct_habits
    {H S F : Type} (species : H → S) (faculty : H → F) (above : H → Prop) (gift study : H)
    (seat : faculty gift = faculty study) (supernatural : above gift) (natural : ¬ above study)
    (measure : ∀ x y, species x = species y → (above x ↔ above y)) :
    faculty gift = faculty study ∧ species gift ≠ species study ∧ gift ≠ study := by
  have distinction := MoralTheologicalVirtues.theological_and_natural_virtues_differ_in_species
    species above gift study supernatural natural measure
  exact ⟨seat,distinction,fun eq => distinction (congrArg species eq)⟩

/-- The two habits have the same bearer of the divine predicates as their
material object. Their formal objects differ with the mode of knowing. -/
theorem wisdom_and_theological_virtue_can_concern_the_same_god_under_distinct_formal_objects
    {H S G M : Type} (species : H → S) (formal : S → M) (mode : H → M) (referent : H → G)
    (wisdom gift : H) (god : G) (science : referent wisdom = god) (revelation : referent gift = god)
    (specification : ∀ h, mode h = formal (species h)) (difference : mode wisdom ≠ mode gift) :
    referent wisdom = referent gift ∧ species wisdom ≠ species gift ∧
    ¬ (∀ h k, referent h = referent k → species h = species k) := by
  have distinct := MoralHabitDistinctions.formal_object_distinguishes_habits
    species formal mode wisdom gift specification difference
  have same := science.trans revelation.symm
  exact ⟨same,distinct,fun all => distinct (all wisdom gift same)⟩

/-- A common root for the affections required by different virtues does not
make every instance of love the theological virtue of charity. -/
theorem ordered_affections_rooted_in_love_can_belong_to_several_distinct_cardinal_habits
    {H A L : Type} (affect : H → A) (root : A → L) (ordered : A → Prop) (love charity : L → Prop)
    (courage justice : H) (different : courage ≠ justice)
    (good : ∀ h, ordered (affect h)) (loves : ∀ a, ordered a → love (root a))
    (ordinary : L) (ordinaryLove : love ordinary ∧ ¬ charity ordinary) :
    ((ordered (affect courage) ∧ love (root (affect courage))) ∧
      (ordered (affect justice) ∧ love (root (affect justice))) ∧ courage ≠ justice) ∧
    ¬ (∀ l, love l → charity l) :=
  ⟨⟨⟨good _,loves _ (good _)⟩,⟨good _,loves _ (good _)⟩,different⟩,
    fun all => ordinaryLove.2 (all ordinary ordinaryLove.1)⟩

/-- On the charitable reading, infused prudence orders moral action to a
right ultimate end. The ensuing necessity of charity does not identify the
habit that orders this particular act with charity. -/
theorem dependence_on_charity_for_the_ultimate_end_can_coexist_with_a_different_proper_act
    {A H W : Type} (infused prudent ordered hasCharity : A → Prop) (a : A)
    (habit : H) (charity : H) (proper : H → W)
    (qualified : infused a) (choice : ∀ x, infused x → prudent x)
    (principles : ∀ x, prudent x → ordered x) (love : ∀ x, ordered x → hasCharity x)
    (tasks : proper habit ≠ proper charity) :
    hasCharity a ∧ habit ≠ charity ∧ proper habit ≠ proper charity := by
  have needed := MoralVirtueConnection.the_completely_virtuous_end_requires_charity
    infused prudent ordered hasCharity a qualified choice principles love
  exact ⟨needed,fun eq => tasks (congrArg proper eq),tasks⟩

end Aquinas.OneDivineObjectKnownUnderTwoAspects
