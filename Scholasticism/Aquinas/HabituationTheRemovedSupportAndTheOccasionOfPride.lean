import Scholasticism.Aquinas.PardonMitigationAndTheKindOfTheChosenObject

namespace Aquinas.HabituationTheRemovedSupportAndTheOccasionOfPride

/-- I-II.88.3, arg. 1. The first objection uses opposition as a bar to disposition. -/
theorem the_exclusion_of_a_disposition_from_an_opposed_kind_depends_on_the_sense_of_opposition_being_assumed
    {K : Type}
    (light grave : K)
    (opposed disposes : K → K → Prop)
    (division : opposed light grave)
    (excludes : ∀ x y, opposed x y → ¬ disposes x y) :
    ¬ disposes light grave := excludes _ _ division

/-- I-II.88.3, ad 1. Aquinas appeals to a prior disposition in a subject which comes to receive a substantial form. Distinct modes of predication permit an order of preparation. -/
theorem an_accidental_disposition_and_a_substantial_form_supply_an_instance_of_distinct_modes_with_a_real_order_of_preparation
    {D : Type}
    (quality form : D)
    (accidental substantial : D → Prop)
    (prepares : D → D → Prop)
    (cases : accidental quality ∧ substantial form)
    (distinction : ∀ d, substantial d → ¬ accidental d)
    (disposition : prepares quality form) :
    (quality ≠ form ∧ prepares quality form) ∧ ¬ (∀ x y, x ≠ y → ¬ prepares x y) := by
  have n := fun (eq : quality = form) => distinction _ cases.2 (eq ▸ cases.1)
  exact ⟨⟨n,disposition⟩,fun all => all _ _ n disposition⟩

/-- I-II.88.3, arg. 2. Aristotle’s rule about habits like their acts establishes the restriction for direct production. -/
theorem a_species_preserving_rule_for_direct_habituation_excludes_producing_a_different_species_under_that_rule
    {K : Type}
    (first later : K)
    (direct : K → K → Prop)
    (different : first ≠ later)
    (likeness : ∀ x y, direct x y → x = y) :
    ¬ direct first later := fun h => different (likeness _ _ h)

/-- I-II.88.3, ad 2. The second reply specifies the common genus within which the acts differ. A relation to a shared norm is weaker than sameness of species. -/
theorem acts_with_distinct_specific_objects_can_share_the_wider_defect_of_disregarding_due_order
    {A K : Type}
    (lesser greater : A)
    (kind : A → K)
    (disregards : A → Prop)
    (species : kind lesser ≠ kind greater)
    (disorder : disregards lesser ∧ disregards greater) :
    (disregards lesser ∧ disregards greater) ∧ ¬ (∀ a b, disregards a → disregards b → kind a = kind b) := ⟨disorder,fun all => species (all _ _ disorder.1 disorder.2)⟩

/-- I-II.88.3, arg. 3. In Augustine’s Rule the contribution of property can occasion pride. The objection makes the occasion a sufficient condition for classifying the gift. -/
theorem counting_every_occasion_of_pride_as_a_venial_fault_would_classify_a_good_gift_to_the_community_as_a_fault
    {A : Type}
    (gift : A)
    (good occasion faulty : A → Prop)
    (contribution : good gift)
    (danger : occasion gift)
    (proposed : ∀ a, occasion a → faulty a) :
    good gift ∧ faulty gift := ⟨contribution,proposed _ danger⟩

/-- I-II.88.3, ad 3. Distinguish the contribution as material for a later act of pride from an inherently disordered disposition toward it. -/
theorem the_gift_about_which_a_person_boasts_can_be_good_without_having_an_inherent_tendency_to_boasting
    {A : Type}
    (gift : A)
    (good occasion inherentlyPrepares : A → Prop)
    (generosity : good gift)
    (temptation : occasion gift)
    (upright : ∀ a, good a → ¬ inherentlyPrepares a) :
    (occasion gift ∧ ¬ inherentlyPrepares gift) ∧ ¬ (∀ a, occasion a → inherentlyPrepares a) := by
  have n := upright _ generosity
  exact ⟨⟨temptation,n⟩,fun all => n (all _ temptation)⟩

/-- I-II.88.3, s. c.. Sirach 19:1 supplies gradual decline under a stated condition. The moral interpreter applies it to the preparation for a later fall. -/
theorem sirachs_warning_about_disregarding_little_things_identifies_a_gradual_decline_without_saying_the_grave_act_already_exists
    {P : Type}
    (agent : P)
    (despises declines disposed : P → Prop)
    (neglect : despises agent)
    (sirach : ∀ p, despises p → declines p)
    (reading : ∀ p, declines p → disposed p) :
    declines agent ∧ disposed agent := ⟨sirach _ neglect,reading _ (sirach _ neglect)⟩

/-- I-II.88.3, co.. Direct habituation strengthens the impulse to the same sort of act. Repeated omission can also dispose indirectly to a specifically different act through removal of a restraint. -/
theorem a_habit_can_point_to_its_own_operation_as_an_end_and_can_also_weaken_a_distinct_restraint
    {P : Type}
    (agent : P)
    (accustomed weakens indirectly strength maySetAsEnd : P → Prop)
    (practice : accustomed agent)
    (omission : ∀ p, accustomed p → weakens p)
    (indirect : ∀ p, weakens p → indirectly p)
    (repetition : ∀ p, accustomed p → strength p)
    (conation : ∀ p, strength p → maySetAsEnd p) :
    (strength agent ∧ maySetAsEnd agent) ∧ (weakens agent ∧ indirectly agent) := by
  have i := Aquinas.MoralVenialMortal.habitual_small_disorders_can_remove_a_restraint accustomed weakens indirectly agent practice omission indirect
  exact ⟨⟨repetition _ practice,conation _ (repetition _ practice)⟩,omission _ practice,i⟩

end Aquinas.HabituationTheRemovedSupportAndTheOccasionOfPride
