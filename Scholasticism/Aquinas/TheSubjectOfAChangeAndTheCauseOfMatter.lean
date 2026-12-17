import Scholasticism.Aquinas.ParticipatedBeingAndTheNecessityOfItsCause

namespace Aquinas.Prima

/-- ST I. 44.2, arg. 1 The regress of underlying subjects. -/
theorem applying_the_subject_requirement_of_natural_change_to_every_production_would_exclude_prime_matter
    (Kind : Type)
    (matter : Kind)
    (made : Kind → Prop)
    (underlies : Kind → Kind → Prop)
    (subjectRule : ∀ x, made x → (∃ s, underlies s x))
    (ultimate : ∀ s, ¬ underlies s matter)
    : ¬ made matter ∧ ¬ (∃ x, x = matter ∧ made x) := by
  have no := fun h => (subjectRule _ h).elim (fun s relation => ultimate s relation)
  exact ⟨no,fun ⟨_,eq,h⟩ => no (eq ▸ h)⟩

/-- ST I. 44.2, arg. 2 Contrasted principles and independent principles. -/
theorem the_opposition_of_active_and_passive_principles_does_not_itself_state_that_neither_depends_on_the_other
    (Kind : Type)
    (god matter : Kind)
    (opposed causes : Kind → Kind → Prop)
    (division : opposed god matter)
    (symmetry : ∀ x y, opposed x y → opposed y x)
    (bridge : ∀ x y, opposed x y → ¬ causes x y)
    : ¬ causes god matter ∧ ¬ causes matter god := ⟨bridge _ _ division,bridge _ _ (symmetry _ _ division)⟩

/-- ST I. 44.2, arg. 3 What a thing made must have in act. -/
theorem the_argument_from_actual_agency_excludes_an_independently_actual_piece_of_pure_potency
    (Kind : Type)
    (primeMatter : Kind)
    (madeOnItsOwn actualOnItsOwn purePotency : Kind → Prop)
    (product : ∀ x, madeOnItsOwn x → actualOnItsOwn x)
    (opposition : ∀ x, purePotency x → ¬ actualOnItsOwn x)
    (matter : purePotency primeMatter)
    : ¬ actualOnItsOwn primeMatter ∧ ¬ madeOnItsOwn primeMatter := ⟨opposition _ matter,fun thing => opposition _ matter (product _ thing)⟩

/-- ST I. 44.2, s. c. Augustine’s heaven and earth. -/
theorem near_nothing_is_a_created_capacity_to_receive_form_rather_than_the_absence_of_anything_formable
    (Kind : Type)
    (heaven matter : Kind)
    (created nearGod nearNothing formable absent : Kind → Prop)
    (upper : created heaven ∧ nearGod heaven)
    (lower : created matter ∧ nearNothing matter ∧ formable matter)
    (capacity : ∀ x, formable x → ¬ absent x)
    : (created heaven ∧ created matter ∧ ¬ absent matter) ∧ ¬ (∀ x, nearNothing x → absent x) := by
  have real := capacity _ lower.2.2
  exact ⟨⟨upper.1,lower.1,real⟩,fun collapses => real (collapses _ lower.2.1)⟩

/-- ST I. 44.2, co. Three scopes of causal inquiry. -/
theorem explaining_why_one_body_is_dense_and_why_it_has_a_species_leaves_open_why_its_matter_exists
    (Kind Person : Type)
    (density species matter : Kind)
    (alteration generation universal : Person)
    (explains : Person → Kind → Prop)
    (first : explains alteration density ∧ ¬ explains alteration species)
    (second : explains generation species ∧ ¬ explains generation matter)
    (last : explains universal species ∧ explains universal matter)
    : (alteration ≠ generation ∧ generation ≠ universal) ∧ (explains universal matter ∧ ¬ explains generation matter) := by
  exact ⟨⟨fun eq => first.2 (eq.symm ▸ second.1),fun eq => second.2 (eq.symm ▸ last.2)⟩,last.2,second.2⟩

/-- ST I. 44.2, co. The inclined circle and the exemplars. -/
theorem a_cycle_accounting_for_recurrent_generation_can_presuppose_the_matter_which_generation_changes
    (Kind : Type)
    (circle pattern matter : Kind)
    (accountsForChange accountsForForm presupposes explainsRecipientsBeing : Kind → Prop)
    (examples : accountsForChange circle ∧ accountsForForm pattern)
    (assumptions : presupposes circle ∧ presupposes pattern)
    (limits : ∀ x, presupposes x → ¬ explainsRecipientsBeing x)
    (capacity : ¬ accountsForForm matter)
    : (accountsForChange circle ∧ ¬ explainsRecipientsBeing circle) ∧ (accountsForForm pattern ∧ ¬ explainsRecipientsBeing pattern) ∧ pattern ≠ matter := by
  exact ⟨⟨examples.1,limits _ assumptions.1⟩,⟨examples.2,limits _ assumptions.2⟩,fun e => capacity (e ▸ examples.2)⟩

/-- ST I. 44.2, co. The universal cause and the material principle. -/
theorem a_cause_of_the_composite_under_every_aspect_of_its_being_must_reach_the_material_constituent
    (Kind Person : Type)
    (thing : Kind)
    (matter : Person)
    (constitutes : Person → Kind → Prop)
    (contributes fromFirst fromGenerator : Person → Prop)
    (material : constitutes matter thing)
    (constitution : ∀ f x, constitutes f x → contributes f)
    (universal : ∀ f, contributes f → fromFirst f)
    (presupposed : ¬ fromGenerator matter)
    : (fromFirst matter ∧ ¬ fromGenerator matter) ∧ ¬ (∀ f, fromFirst f → fromGenerator f) := by
  have first := prime_matter_depends_on_the_cause_of_being Kind Person thing matter constitutes contributes fromFirst material constitution universal
  exact ⟨⟨first,presupposed⟩,fun collapse => presupposed (collapse _ first)⟩

/-- ST I. 44.2, ad 1 Aristotle’s conclusion about becoming. -/
theorem changing_from_form_to_form_presupposes_a_subject_without_making_the_universal_production_of_that_subject_impossible
    (Kind : Type)
    (matter : Kind)
    (particularChange universallyProduced : Kind → Prop)
    (hasSubject : Kind → Prop)
    (change : ∀ x, particularChange x → hasSubject x)
    (matterData : ¬ hasSubject matter ∧ universallyProduced matter)
    : (universallyProduced matter ∧ ¬ particularChange matter) ∧ ¬ (∀ x, universallyProduced x → hasSubject x) := ⟨⟨matterData.2,fun ch => matterData.1 (change _ ch)⟩,fun all => matterData.1 (all _ matterData.2)⟩

/-- ST I. 44.2, ad 2 Why the first passive principle can have a cause. -/
theorem the_explanatory_priority_of_actuality_is_compatible_with_an_opposition_between_action_and_passivity
    (Kind : Type)
    (god matter : Kind)
    (actualAgent potential : Kind → Prop)
    (causedBy derivesPower : Kind → Kind → Prop)
    (first : actualAgent god)
    (passivePrinciple : potential matter)
    (dependence : ∀ x, potential x → (∃ a, actualAgent a ∧ causedBy x a))
    (reduction : ∀ a, actualAgent a → a = god ∨ derivesPower a god)
    (transmission : ∀ x a, causedBy x a → derivesPower a god → causedBy x god)
    : causedBy matter god ∧ ¬ (∀ x a, potential x → actualAgent a → ¬ causedBy x a) := by
  obtain ⟨a,h,c⟩ := dependence _ passivePrinciple
  have dep : causedBy matter god := (reduction _ h).elim (fun eq => eq ▸ c) (transmission _ _ c)
  exact ⟨dep,fun law => law _ _ passivePrinciple first dep⟩

/-- ST I. 44.2, ad 3 Creation together with form. -/
theorem created_matter_can_belong_to_an_actual_whole_without_being_actual_apart_from_form
    (Kind Person : Type)
    (body : Kind)
    (matter form : Person)
    (belongs : Person → Kind → Prop)
    (producedWith : Person → Kind → Prop)
    (actualWhole : Kind → Prop)
    (actualApart : Person → Prop)
    (constituents : belongs matter body ∧ belongs form body)
    (whole : actualWhole body)
    (totality : ∀ f, belongs f body → producedWith f body)
    (potency : ¬ actualApart matter)
    : (actualWhole body ∧ producedWith matter body ∧ producedWith form body) ∧ ¬ (∀ f, producedWith f body → actualApart f) := by
  have m := totality _ constituents.1
  exact ⟨⟨whole,m,totality _ constituents.2⟩,fun all => potency (all _ m)⟩

/-- ST I. 44.2, ad 3 The Master’s account of confused matter. -/
theorem formlessness_in_the_sense_of_undifferentiated_arrangement_is_compatible_with_something_actually_formed
    (Person Kind : Type)
    (matter : Person)
    (mixture arrangement : Kind)
    (hasForm : Person → Kind → Prop)
    (initial : hasForm matter mixture)
    (undifferentiated : ¬ hasForm matter arrangement)
    : ((∃ f, hasForm matter f) ∧ mixture ≠ arrangement) ∧ ¬ ((¬ hasForm matter arrangement) → (∀ f, ¬ hasForm matter f)) := by
  have graded := Lombard.lack_of_a_differentiated_form_need_not_leave_matter_without_any_form matter mixture arrangement hasForm initial undifferentiated
  exact ⟨graded,fun universal => universal undifferentiated mixture initial⟩

end Aquinas.Prima
