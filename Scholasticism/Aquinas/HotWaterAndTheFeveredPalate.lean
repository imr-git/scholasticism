import Scholasticism.Aquinas.MoralDelight

namespace Aquinas.HotWaterAndTheFeveredPalate

/-- I–II.31.7 co. Reason is specific to human nature, while the common
bodily constitution includes powers aimed at preservation. A classification
reduced to either ground alone leaves some of Aquinas's examples out. -/
theorem contemplation_and_nourishment_require_both_senses_of_human_nature
    {G : Type} (truth food : G) (rational bodily natural : G → Prop)
    (knowledge : rational truth ∧ ¬ bodily truth) (nutrition : bodily food ∧ ¬ rational food)
    (grounds : ∀ g, natural g ↔ rational g ∨ bodily g) :
    natural truth ∧ natural food ∧ ¬ (∀ g, natural g → bodily g) ∧ ¬ (∀ g, natural g → rational g) := by
  have t := (grounds truth).mpr (Or.inl knowledge.1)
  have f := (grounds food).mpr (Or.inr nutrition.1)
  exact ⟨t, f, fun only => knowledge.2 (only truth t), fun only => nutrition.2 (only food f)⟩

/-- I–II.31.7 arg. 1 and arg. 3. Heated water can heat another thing
through the quality it has acquired. Keeping its nature fixed while
varying its state changes what it does by virtue of the present quality. -/
theorem water_can_communicate_an_acquired_heat_without_heat_becoming_essential_to_water :
    ∃ water hot canWarm : Bool → Prop, (∀ t, water t) ∧ (∀ t, canWarm t ↔ hot t) ∧
      ¬ canWarm false ∧ canWarm true ∧ ¬ (∀ t, water t → hot t) := by
  refine ⟨fun _ => True, fun t => t = true, fun t => t = true, fun _ => trivial,
    fun _ => Iff.rfl, by decide, rfl, ?_⟩
  exact fun all => Bool.noConfusion (all false trivial)

/-- I–II.31.7 s.c., co. The general account of a disposition and the
species norm permits opposite responses in the healthy and fevered
subject. It does not alter the good's material identity. -/
theorem one_taste_can_please_the_fevered_person_and_fail_to_please_the_healthy_person
    {P G : Type} (sick healthy : P) (taste : G) (species : G → Prop)
    (fits enjoys : P → G → Prop) (abnormal : ¬ species taste)
    (fitsNow : fits sick taste) (doesNotFit : ¬ fits healthy taste)
    (response : ∀ p g, enjoys p g ↔ fits p g) :
    enjoys sick taste ∧ ¬ enjoys healthy taste ∧ ¬ species taste ∧ sick ≠ healthy := by
  have current :=  Aquinas.MoralDelight.individual_disposition_and_species_norm
    species fits enjoys sick taste fitsNow abnormal (fun p g h => (response p g).mpr h)
  have h : ¬ enjoys healthy taste := fun j => doesNotFit ((response _ _).mp j)
  exact ⟨current.1, h, current.2, fun eq => h (eq ▸ current.1)⟩

/-- I–II.31.7 arg. 2. An external force opposing the current inclination
can cause distress. A locally welcome departure from the norm supplies
no such force merely through its departure. -/
theorem a_departure_from_the_species_norm_need_not_be_imposed_against_the_present_inclination :
    ∃ fitting welcomed forced painful : Bool → Prop, (∀ t, forced t → painful t) ∧
      (forced true ∧ painful true) ∧ (¬ fitting false ∧ welcomed false ∧ ¬ forced false ∧ ¬ painful false) :=
  ⟨fun t => t = true, fun t => t = false, fun t => t = true, fun t => t = true,
    fun _ h => h, ⟨rfl,rfl⟩, ⟨by decide,rfl,by decide,by decide⟩⟩

/-- I–II.31.7 co. The Summa gives a constitutional example and the
Ethics commentary a habitual one for eating earth or charcoal. The
same reported enjoyment is insufficient to infer just one etiology. -/
theorem reporting_the_same_pleasure_does_not_identify_its_origin_in_constitution_or_habit :
    ∃ (pleased bodily habit : Bool → Prop), (∀ p, pleased p) ∧
      (bodily false ∧ ¬ habit false) ∧ (habit true ∧ ¬ bodily true) ∧
      ¬ ∃ f : Prop → Prop, ∀ p, bodily p ↔ f (pleased p) := by
  refine ⟨fun _ => True, fun p => p = false, fun p => p = true, fun _ => trivial,
    ⟨rfl, by decide⟩, ⟨rfl, by decide⟩, ?_⟩
  rintro ⟨f, h⟩
  exact Bool.noConfusion ((h true).mpr ((h false).mp rfl))

end Aquinas.HotWaterAndTheFeveredPalate
