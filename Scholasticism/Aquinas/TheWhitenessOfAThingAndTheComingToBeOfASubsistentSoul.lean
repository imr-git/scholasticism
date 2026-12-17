import Scholasticism.Aquinas.TheBreathOfLifeAndTheDifferenceBetweenMakingAndMaterialOrigin

namespace Aquinas.Prima

/-- ST I. 90.2, arg. 1 The inference from an element of potency. -/
theorem receptivity_to_existence_is_material_in_one_respect_without_proving_that_a_substrate_existed_before_the_soul
    (Thing : Type)
    (soul : Thing)
    (receptive pureAct previousMaterial : Thing → Prop)
    (receives : receptive soul)
    (pure : ∀ x, pureAct x → ¬ receptive x)
    (preceding : ¬ previousMaterial soul)
    : (¬ pureAct soul ∧ receptive soul) ∧ ¬ (∀ x, receptive x → previousMaterial x) := by
  exact ⟨⟨fun h => pure _ h receives,receives⟩,fun every => preceding (every _ receives)⟩

/-- ST I. 90.2, arg. 2 Two predicates of the same matter. -/
theorem matter_can_be_in_potency_to_a_living_composite_without_containing_the_power_to_produce_every_form_that_actualizes_it
    (Matter Form : Type)
    (body : Matter)
    (soul : Form)
    (receives activelyProduces : Matter → Form → Prop)
    (actualizes : Form → Matter → Prop)
    (form : actualizes soul body)
    (reception : ∀ f m, actualizes f m → receives m f)
    (beyond : ¬ activelyProduces body soul)
    : (receives body soul ∧ ¬ activelyProduces body soul) ∧ ¬ (∀ m f, receives m f → activelyProduces m f) := by
  have h := reception _ _ form
  exact ⟨⟨h,beyond⟩,fun all => beyond (all _ _ h)⟩

/-- ST I. 90.2, arg. 3 Extending the conclusion to every form. -/
theorem extending_creation_from_one_form_to_every_form_would_remove_generated_forms_only_under_two_further_assumptions
    (Thing : Type)
    (soul other : Thing)
    (form created generated : Thing → Prop)
    (soulCase : form soul ∧ created soul)
    (otherCase : form other ∧ generated other)
    (modes : ∀ x, generated x → ¬ created x)
    : (created soul ∧ ¬ created other) ∧ soul ≠ other ∧ ¬ (∀ x, form x → created x) := by
  have no := modes _ otherCase.2
  exact ⟨⟨soulCase.2,no⟩,fun eq => no (eq ▸ soulCase.2),fun all => no (all _ otherCase.1)⟩

/-- ST I. 90.2, s. c. Genesis names the human made to the image. -/
theorem the_creation_of_the_human_in_the_image_reaches_the_intellectual_principle_under_the_stated_interpretation_of_genesis
    (Thing : Type)
    (human soul : Thing)
    (imageBy createdAsImage made : Thing → Prop)
    (principleOf : Thing → Thing → Prop)
    (genesis : createdAsImage human)
    (intellectual : principleOf soul human ∧ imageBy soul)
    (interpretation : ∀ x p, createdAsImage x → principleOf p x → imageBy p → made p)
    : (createdAsImage human ∧ made soul) ∧ (∃ p, principleOf p human ∧ imageBy p ∧ made p) := by
  have h := interpretation _ _ genesis intellectual.1 intellectual.2
  exact ⟨⟨genesis,h⟩,⟨soul,intellectual.1,intellectual.2,h⟩⟩

/-- ST I. 90.2, co. What the whitening example establishes. -/
theorem whiteness_begins_in_the_subject_that_becomes_white_while_the_subsistent_soul_has_its_own_act_of_being
    (Thing : Type)
    (whiteness soul subject : Thing)
    (subsists properBeginning dependentBeginning : Thing → Prop)
    (comesToHave : Thing → Thing → Prop)
    (white : comesToHave subject whiteness ∧ ¬ subsists whiteness)
    (dependent : ∀ x f, comesToHave x f → ¬ subsists f → dependentBeginning f)
    (perSe : ∀ x, properBeginning x ↔ subsists x)
    (rational : subsists soul)
    : (dependentBeginning whiteness ∧ ¬ properBeginning whiteness) ∧ properBeginning soul ∧ whiteness ≠ soul := by
  exact ⟨⟨dependent _ _ white.1 white.2,fun h => white.2 ((perSe _).mp h)⟩,(perSe _).mpr rational,fun eq => white.2 (eq.symm ▸ rational)⟩

/-- ST I. 90.2, co. The exhaustive alternatives for prior matter. -/
theorem excluding_bodily_formation_and_the_transmutation_of_a_spirit_supplies_the_missing_disjunction_in_the_creation_proof
    (Thing : Type)
    (soul : Thing)
    (produced bodilyOrigin spiritualOrigin created corporeal transformedSpirit : Thing → Prop)
    (begins : produced soul)
    (ways : ∀ x, produced x → bodilyOrigin x ∨ spiritualOrigin x ∨ created x)
    (consequence : ∀ x, bodilyOrigin x → corporeal x)
    (conversion : ∀ x, spiritualOrigin x → transformedSpirit x)
    (incorporeal : ¬ corporeal soul)
    (stable : ¬ transformedSpirit soul)
    : created soul ∧ ¬ bodilyOrigin soul ∧ ¬ spiritualOrigin soul := by
  have noBody := fun h => incorporeal (consequence _ h)
  have noSpirit := fun h => stable (conversion _ h)
  have made := a_subsistent_soul_comes_to_be_without_preexisting_matter Thing soul produced bodilyOrigin spiritualOrigin created begins ways noBody noSpirit
  exact ⟨made,noBody,noSpirit⟩

/-- ST I. 90.2, ad 1 What serves as material in the analogy. -/
theorem the_souls_essence_and_its_participated_existence_can_be_simultaneous_under_a_relation_of_reception
    (Thing : Type)
    (essence existence : Thing)
    (firstAt : Thing → Nat)
    (receives : Thing → Thing → Prop)
    (dependent : receives essence existence)
    (simultaneous : firstAt essence = firstAt existence)
    : (receives essence existence ∧ ¬ firstAt essence < firstAt existence) ∧ ¬ (∀ x y, receives x y → firstAt x < firstAt y) := by
  have no : ¬ firstAt essence < firstAt existence := by omega
  exact ⟨⟨dependent,no⟩,fun law => no (law _ _ dependent)⟩

/-- ST I. 90.2, ad 1 The conditional account of spiritual matter. -/
theorem even_a_hypothesized_spiritual_matter_of_the_soul_would_require_a_different_form_to_ground_transmutation
    (Form : Type)
    (present : Form)
    (replaceableBy : Form → Prop)
    (corruptible : Prop)
    (replacement : ∀ f, f ≠ present → replaceableBy f → corruptible)
    (durable : ¬ corruptible)
    : (∀ f, replaceableBy f → f = present) ∧ ¬ (∃ f, f ≠ present ∧ replaceableBy f) := by
  classical
  constructor
  · intro f h
    by_contra ne
    exact durable (replacement _ ne h)
  · rintro ⟨f,ne,h⟩
    exact durable (replacement _ ne h)

/-- ST I. 90.2, ad 2 Which potentiality would have to become actual. -/
theorem a_form_whose_being_exceeds_bodily_capacity_cannot_be_educed_from_that_bodys_own_potential
    (Form : Type)
    (soul : Form)
    (educed withinCapacity dependsOnBody subsistsApart receivable : Form → Prop)
    (transition : ∀ f, educed f → withinCapacity f)
    (dependence : ∀ f, withinCapacity f → dependsOnBody f)
    (independent : ∀ f, dependsOnBody f → ¬ subsistsApart f)
    (ownAct : subsistsApart soul)
    (body : receivable soul)
    : (¬ educed soul ∧ ¬ withinCapacity soul) ∧ ¬ (∀ f, receivable f → educed f) := by
  have beyond := fun h => independent _ (dependence _ h) ownAct
  have no := fun h => beyond (transition _ h)
  exact ⟨⟨no,beyond⟩,fun law => no (law _ body)⟩

/-- ST I. 90.2, ad 3 The reply to the third objection. -/
theorem the_subsistent_form_and_the_form_that_only_begins_with_its_composite_do_not_satisfy_the_equal_reason_premise
    (Thing : Type)
    (soul ordinary : Thing)
    (form subsists properlyBecomes : Thing → Prop)
    (both : form soul ∧ form ordinary)
    (contrast : subsists soul ∧ ¬ subsists ordinary)
    (ground : ∀ x, properlyBecomes x ↔ subsists x)
    : (properlyBecomes soul ∧ ¬ properlyBecomes ordinary) ∧ ¬ (∀ x y, form x → form y → (properlyBecomes x ↔ properlyBecomes y)) := by
  have yes := (ground _).mpr contrast.1
  have no := fun h => contrast.2 ((ground _).mp h)
  exact ⟨⟨yes,no⟩,fun law => no ((law _ _ both.1 both.2).mp yes)⟩

end Aquinas.Prima
