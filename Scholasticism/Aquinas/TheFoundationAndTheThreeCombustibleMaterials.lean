import Scholasticism.Lombard.FinalRepentanceAndVenialFaultsArguments
import Scholasticism.Aquinas.HabitualSplendorAndTheBridalImageInEphesians

namespace Aquinas.TheFoundationAndTheThreeCombustibleMaterials

/-- I-II.89.2, arg. 1. The objection construes being built upon in the strict structural sense. -/
theorem if_only_structural_members_can_be_called_built_upon_the_foundation_a_defect_outside_the_structure_is_excluded
    {X : Type}
    (material : X)
    (structural builtUpon : X → Prop)
    (extraneous : ¬ structural material)
    (restricted : ∀ x, builtUpon x → structural x) :
    ¬ builtUpon material := fun h => extraneous (restricted _ h)

/-- I-II.89.2, ad 1. Aquinas interprets the preposition by the Psalm about being by the rivers of Babylon. Combustible contents can be beside the foundation and removed without its destruction. -/
theorem the_locative_reading_of_upon_allows_the_material_to_be_beside_a_building_without_being_a_structural_part
    {X : Type}
    (store : X)
    (beside structural removable atopInBroadSense : X → Prop)
    (position : beside store)
    (contents : ¬ structural store ∧ removable store)
    (sense : ∀ x, beside x → atopInBroadSense x) :
    (atopInBroadSense store ∧ ¬ structural store ∧ removable store) ∧ ¬ (∀ x, atopInBroadSense x → structural x) := by
  have p := sense _ position
  exact ⟨⟨p,contents⟩,fun h => contents.1 (h _ p)⟩

/-- I-II.89.2, arg. 2. The objection tests a universal promise without regard to the foundation. Its counterexample concerns the condition under which the figure applies. -/
theorem lesser_faults_in_a_person_dying_with_grave_fault_challenge_an_unrestricted_promise_to_everyone_with_the_materials
    {P : Type}
    (person : P)
    (possesses saved : P → Prop)
    (lesser : possesses person)
    (exception : ¬ saved person) :
    ¬ (∀ p, possesses p → saved p) := fun h => exception (h _ lesser)

/-- I-II.89.2, ad 2. Ephesians 3:17 supplies the condition of being rooted in charity. Remaining material alone cannot witness that the foundation remains. -/
theorem faith_formed_by_charity_limits_the_promise_even_where_two_people_have_the_combustible_materials
    {P : Type}
    (first second : P)
    (material charity foundation underPromise : P → Prop)
    (both : material first ∧ material second)
    (difference : charity first ∧ ¬ charity second)
    (rule : ∀ p, foundation p ↔ charity p)
    (scope : ∀ p, underPromise p ↔ material p ∧ foundation p) :
    (underPromise first ∧ ¬ underPromise second) ∧ ¬ (∀ p, material p → underPromise p) := by
  have a := (scope _).mpr ⟨both.1,(rule _).mpr difference.1⟩
  have n := fun h => difference.2 ((rule _).mp ((scope _).mp h).2)
  exact ⟨⟨a,n⟩,fun h => n (h _ both.2)⟩

/-- I-II.89.2, arg. 3. The objection combines Paul’s categories with 1 John 1:8. A person can have both an act of charity and a fault. -/
theorem the_same_person_can_do_works_of_charity_and_need_forgiveness_therefore_the_two_dispositions_cannot_be_separated_simply_by_occurrence_of_fault
    {P : Type}
    (person : P)
    (loves sins : P → Prop)
    (virtue : loves person)
    (daily : sins person) :
    (loves person ∧ sins person) ∧ ¬ (∀ p, loves p → ¬ sins p) := ⟨⟨virtue,daily⟩,fun h => h _ virtue daily⟩

/-- I-II.89.2, ad 3. Lombard IV.21 likewise separates a mature person’s occasional fault from continuing attachment. Aquinas adduces the frequency with which charity removes these faults. -/
theorem an_occasional_fault_quickly_removed_by_charity_does_not_amount_to_building_with_a_lasting_attachment
    {P : Type}
    (mature : P)
    (sins attached builds fervent quicklyCleared : P → Prop)
    (fault : sins mature)
    (detached : ¬ attached mature)
    (figure : ∀ p, builds p → attached p)
    (activity : fervent mature)
    (cleansing : ∀ p, fervent p → quicklyCleared p) :
    quicklyCleared mature ∧ ¬ (∀ p, sins p → builds p) := by
  have n := Lombard.admitting_venial_faults_does_not_imply_building_with_combustible_materials mature sins attached builds fault detached figure
  exact ⟨cleansing _ activity,n⟩

/-- I-II.89.2, arg. 4. The objection assumes one figure per degree. Four distinct natural-number degrees already exceed any three representatives. -/
theorem four_distinct_degrees_cannot_be_exhausted_by_three_materials_if_each_must_have_its_own_degree
    (a b c : Nat)
    (limits : a < b ∧ b < c) :
    ∃ d, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  exact ⟨c+1,by omega,by omega,by omega⟩

/-- I-II.89.2, ad 4. Lombard already orders wood, hay and stubble by duration. Aquinas invokes the beginning, middle and end in Aristotle to explain representation of the range by three. -/
theorem the_three_materials_can_mark_an_order_of_attachment_without_exhausting_all_individual_degrees
    {M : Type}
    (wood hay stubble : M)
    (weight duration : M → Nat)
    (first : weight stubble < weight hay)
    (second : weight hay < weight wood)
    (order : ∀ a b, weight a < weight b → duration a < duration b) :
    (duration stubble < duration hay ∧ duration hay < duration wood ∧ duration stubble < duration wood) ∧ duration stubble ≠ duration wood := by
  have h := Lombard.the_ordering_of_wood_hay_and_stubble_marks_different_durations_of_purification_under_the_interpretation wood hay stubble weight duration first second order
  exact ⟨h,Nat.ne_of_lt h.2.2⟩

/-- I-II.89.2, s. c.. The loss of the work and the promised survival of the builder are predicated differently in 1 Corinthians 3:15. -/
theorem pauls_builder_who_endures_loss_and_is_saved_gives_a_case_of_loss_without_final_exclusion
    {P : Type}
    (builder : P)
    (suffers saved excluded : P → Prop)
    (fire : suffers builder)
    (promise : saved builder)
    (finality : ∀ p, excluded p → ¬ saved p) :
    (suffers builder ∧ ¬ excluded builder) ∧ ¬ (∀ p, suffers p → excluded p) := by
  have n := fun h => finality _ h promise
  exact ⟨⟨fire,n⟩,fun h => n (h _ fire)⟩

/-- I-II.89.2, co.. Aquinas joins Paul’s saved builder and Galatians 5. His second exclusion concerns good work itself: the excessive attachment mixed with the household duty supplies the combustible material. -/
theorem the_preserved_foundation_and_the_warning_in_galatians_exclude_unremitted_works_of_the_flesh_as_the_figure_of_the_saved_builder
    {P : Type}
    (builder : P)
    (attached removed stands saved persistsInGrave goodCare : P → Prop)
    (cleared : attached builder ∧ removed builder)
    (foundation : stands builder)
    (promise : ∀ p, removed p → stands p → saved p)
    (galatians : ∀ p, persistsInGrave p → ¬ saved p)
    (duty : goodCare builder) :
    (attached builder ∧ goodCare builder ∧ saved builder) ∧ ¬ persistsInGrave builder := by
  have h := Aquinas.MoralVenialEffects.removable_material_can_leave_the_foundation_intact attached removed stands saved builder cleared foundation promise
  exact ⟨⟨h.1,duty,h.2⟩,fun g => galatians _ g h.2⟩

end Aquinas.TheFoundationAndTheThreeCombustibleMaterials
