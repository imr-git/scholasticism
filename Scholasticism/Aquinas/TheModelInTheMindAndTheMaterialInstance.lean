import Scholasticism.Aquinas.TheSubjectOfAChangeAndTheCauseOfMatter

namespace Aquinas.Prima

/-- ST I. 44.3, arg. 1 How close must a likeness be. -/
theorem remoteness_from_the_divine_species_excludes_exemplarity_only_if_every_copy_shares_its_exemplars_species
    (Kind : Type)
    (god creature : Kind)
    (sameSpecies madeAfter : Kind → Kind → Prop)
    (distance : ¬ sameSpecies creature god)
    (reading : ∀ x y, madeAfter x y → sameSpecies x y)
    : ¬ madeAfter creature god ∧ ¬ (∀ x, madeAfter x god) := by
  have no := fun h => distance (reading _ _ h)
  exact ⟨no,fun all => no (all _)⟩

/-- ST I. 44.3, arg. 2 This human and humanity itself. -/
theorem the_inference_from_a_material_individual_to_a_separate_human_exemplar_requires_an_intraspecific_source
    (Kind : Type)
    (individual : Kind)
    (participant human separate : Kind → Prop)
    (sameSpecies : Kind → Kind → Prop)
    (caseData : participant individual ∧ human individual)
    (stronger : ∀ x, participant x → (∃ y, separate y ∧ sameSpecies x y))
    (common : ∀ x y, human x → sameSpecies x y → human y)
    : ∃ y, separate y ∧ human y := by
  obtain ⟨y,s,h⟩ := stronger _ caseData.1
  exact ⟨y,s,common _ _ caseData.2 h⟩

/-- ST I. 44.3, arg. 3 What science and definition concern. -/
theorem the_universal_scope_of_a_definition_does_not_alone_supply_its_object_with_separate_subsistence
    (Kind : Type)
    (humanity : Kind)
    (definedUniversally abstractInThought subsistsApart : Kind → Prop)
    (definition : definedUniversally humanity)
    (omission : ∀ x, definedUniversally x → abstractInThought x)
    (transfer : ∀ x, abstractInThought x → subsistsApart x)
    : abstractInThought humanity ∧ subsistsApart humanity := by
  have abstraction := omission _ definition
  exact ⟨abstraction,transfer _ abstraction⟩

/-- ST I. 44.3, arg. 4 Being, life and wisdom in Dionysius. -/
theorem the_priority_of_being_to_life_does_not_identify_three_separate_subsisting_causes
    (Person Kind : Type)
    (stone plant mind : Person)
    (being life wisdom : Person → Prop)
    (giverOfBeing giverOfLife giverOfWisdom : Kind)
    (inclusion : (∀ p, wisdom p → life p) ∧ (∀ p, life p → being p))
    (witnesses : (being stone ∧ ¬ life stone) ∧ (life plant ∧ ¬ wisdom plant) ∧ wisdom mind)
    (unity : giverOfBeing = giverOfLife ∧ giverOfLife = giverOfWisdom)
    : (being mind ∧ life mind ∧ wisdom mind) ∧ (¬ (∀ p, being p → life p) ∧ ¬ (∀ p, life p → wisdom p)) ∧ giverOfBeing = giverOfWisdom := by
  have living := inclusion.1 _ witnesses.2.2
  exact ⟨⟨inclusion.2 _ living,living,witnesses.2.2⟩,⟨fun all => witnesses.1.2 (all _ witnesses.1.1),fun all => witnesses.2.1.2 (all _ witnesses.2.1.1)⟩,unity.1.trans unity.2⟩

/-- ST I. 44.3, s. c. The place of the principal reasons. -/
theorem augustines_principal_reasons_in_divine_intelligence_do_not_require_an_external_pattern_for_creation
    (Kind : Type)
    (reason : Kind)
    (firstExemplar divineIdea withinMind outsideStandard : Kind → Prop)
    (caseData : firstExemplar reason)
    (names : ∀ f, firstExemplar f → divineIdea f)
    (place : ∀ f, divineIdea f → withinMind f)
    (incompatibility : ∀ f, withinMind f → ¬ outsideStandard f)
    : (withinMind reason ∧ ¬ outsideStandard reason) ∧ (∀ f, firstExemplar f → ¬ outsideStandard f) := by
  have internal := fun f h => place f (names f h)
  exact ⟨⟨internal _ caseData,incompatibility _ (internal _ caseData)⟩,fun f h => incompatibility _ (internal _ h)⟩

/-- ST I. 44.3, co. Two ways a craft can have a model. -/
theorem the_artisans_external_pattern_and_internal_design_can_each_determine_the_form_produced
    (Kind : Type)
    (sketch internalDesign : Kind)
    (consulted conceived determinesForm externalPattern : Kind → Prop)
    (models : consulted sketch ∧ conceived internalDesign)
    (externalCase : externalPattern sketch ∧ ¬ externalPattern internalDesign)
    (action : ∀ x, consulted x ∨ conceived x → determinesForm x)
    : (determinesForm sketch ∧ determinesForm internalDesign) ∧ ¬ (∀ f, determinesForm f → externalPattern f) := by
  have inside := action _ (Or.inr models.2)
  exact ⟨⟨action _ (Or.inl models.1),inside⟩,fun rule => externalCase.2 (rule _ inside)⟩

/-- ST I. 44.3, co. The order of a differentiated whole. -/
theorem the_intended_distinction_of_natural_things_requires_distinct_accounts_under_one_divine_essence
    (Person Kind : Type)
    (first second whole : Person)
    (plan means : Person → Kind)
    (partOf : Person → Person → Prop)
    (known : Kind → Prop)
    (ideaOf : Kind → Person → Prop)
    (parts : partOf first whole ∧ partOf second whole)
    (distinct : plan first ≠ plan second)
    (wholeKnown : known (plan whole))
    (analysis : ∀ x w, partOf x w → known (plan w) → known (plan x))
    (exemplar : ∀ x, ideaOf (plan x) x)
    (one : means first = means second)
    : (known (plan first) ∧ known (plan second)) ∧ (means first = means second ∧ (∃ f g, f ≠ g ∧ ideaOf f first ∧ ideaOf g second)) := by
  have accounts := an_intended_order_of_a_whole_requires_accounts_of_its_different_parts Person Kind first second whole plan partOf known parts distinct wholeKnown analysis
  have models := one_essence_can_be_considered_under_several_creaturely_modes_of_imitation Person Kind first second plan ideaOf means accounts.2.2 exemplar one
  exact ⟨⟨accounts.1,accounts.2.1⟩,models⟩

/-- ST I. 44.3, co. Derivative exemplars. -/
theorem a_created_prototype_need_not_be_the_first_exemplar_of_what_imitates_it
    (Kind : Type)
    (work prototype god : Kind)
    (modeledOn : Kind → Kind → Prop)
    (firstSource : Kind → Prop)
    (copy : modeledOn work prototype)
    (dependence : modeledOn prototype god)
    (composition : ∀ a b c, modeledOn a b → modeledOn b c → modeledOn a c)
    (firstness : ∀ x, modeledOn x god → ¬ firstSource x)
    : (modeledOn work prototype ∧ modeledOn work god) ∧ ¬ firstSource prototype := ⟨⟨copy,composition _ _ _ copy dependence⟩,firstness _ dependence⟩

/-- ST I. 44.3, ad 1 A building and its design. -/
theorem a_house_can_represent_its_mental_plan_without_sharing_the_designers_species
    (Kind : Type)
    (work creator : Kind)
    (representsPlan sameSpecies modeledOn : Kind → Kind → Prop)
    (likeness : representsPlan work creator)
    (distance : ¬ sameSpecies work creator)
    (exemplar : ∀ w a, representsPlan w a → modeledOn w a)
    : (modeledOn work creator ∧ ¬ sameSpecies work creator) ∧ ¬ (∀ x y, modeledOn x y → sameSpecies x y) := by
  have model := exemplar _ _ likeness
  exact ⟨⟨model,distance⟩,fun rule => distance (rule _ _ model)⟩

/-- ST I. 44.3, ad 2 Why a separate human would fail as the source of humanity. -/
theorem the_materiality_of_the_human_species_excludes_a_separate_immaterial_human_of_that_species
    (Kind : Type)
    (individual higher : Kind)
    (human inMatter separate sourceForIndividual : Kind → Prop)
    (material : ∀ x, human x → inMatter x)
    (isolation : ∀ x, separate x → ¬ inMatter x)
    (particular : human individual)
    (higherCase : separate higher ∧ sourceForIndividual higher)
    : (¬ (∃ x, human x ∧ separate x) ∧ ¬ human higher) ∧ (sourceForIndividual higher ∧ higher ≠ individual) := by
  have no := fun x h s => isolation x s (material x h)
  exact ⟨⟨fun ⟨x,h,s⟩ => no x h s,fun h => no _ h higherCase.1⟩,⟨higherCase.2,fun eq => no _ particular (eq ▸ higherCase.1)⟩⟩

/-- ST I. 44.3, ad 3 The agent intellect’s operation. -/
theorem abstracting_one_species_from_two_material_individuals_does_not_require_a_third_separate_individual
    (Person Kind : Type)
    (first second : Person)
    (account : Person → Kind)
    (human material : Person → Prop)
    (instances : human first ∧ human second)
    (distinct : first ≠ second)
    (one : account first = account second)
    (bodily : ∀ p, human p → material p)
    : (∃ p q, p ≠ q ∧ human p ∧ human q ∧ account p = account q) ∧ ¬ (∃ p, human p ∧ ¬ material p) := ⟨⟨first,second,distinct,instances.1,instances.2,one⟩,fun ⟨p,h,n⟩ => n (bodily p h)⟩

/-- ST I. 44.3, ad 4 Two uses of a name in Divine Names XI. -/
theorem life_itself_can_name_the_transcendent_source_or_a_communicated_power_without_positing_an_intermediate_god
    (Kind : Type)
    (god gift : Kind)
    (calledLife isUltimate isCommunicated isOtherGod : Kind → Prop)
    (usages : calledLife god ∧ calledLife gift)
    (source : isUltimate god ∧ ¬ isCommunicated god)
    (derivative : isCommunicated gift ∧ ¬ isUltimate gift)
    (monotheism : ∀ x, isOtherGod x → isUltimate x)
    : (calledLife god ∧ calledLife gift ∧ god ≠ gift) ∧ (¬ isOtherGod gift ∧ ¬ (∀ x, calledLife x → isUltimate x)) := by
  exact ⟨⟨usages.1,usages.2,fun eq => derivative.2 (eq ▸ source.1)⟩,⟨fun other => derivative.2 (monotheism _ other),fun rule => derivative.2 (rule _ usages.2)⟩⟩

end Aquinas.Prima
