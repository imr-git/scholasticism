import Scholasticism.Aquinas.SensationIntellectAndTheLifeOfTheAnimal
import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments

namespace Aquinas.Prima

/-- ST I. 75.4, arg. 1 The inner and the outer man. -/
theorem inward_renewal_and_outward_decay_distinguish_two_respects_in_pauls_sentence_without_identifying_either_with_the_whole
    (Kind Person : Type)
    (inner outer : Kind)
    (bearer : Kind → Person)
    (renewed : Kind → Prop)
    (same : bearer inner = bearer outer)
    (contrast : renewed inner ∧ ¬ renewed outer)
    : (inner ≠ outer ∧ bearer inner = bearer outer) ∧ ¬ (∀ x y, bearer x = bearer y → (renewed x ↔ renewed y)) := by
  exact ⟨⟨fun e => contrast.2 (e ▸ contrast.1),same⟩,fun all => contrast.2 ((all _ _ same).mp contrast.1)⟩

/-- ST I. 75.4, arg. 2 Particular substance and person. -/
theorem a_particular_human_substance_would_be_a_person_if_particularity_alone_supplied_a_complete_hypostasis
    (Kind : Type)
    (soul : Kind)
    (individualSubstance person humanBeing : Kind → Prop)
    (particular : individualSubstance soul)
    (inference : ∀ x, individualSubstance x → person x)
    (human : ∀ x, person x → humanBeing x)
    : person soul ∧ humanBeing soul := by
  have h := inference _ particular
  exact ⟨h,human _ h⟩

/-- ST I. 75.4, s. c. Varro’s three comparisons. -/
theorem varros_definition_joins_body_and_soul_as_the_two_horses_together_constitute_the_pair
    (Kind : Type)
    (body soul whole : Kind)
    (partOf : Kind → Kind → Prop)
    (constituents : partOf body whole ∧ partOf soul whole)
    (proper : ∀ x y, partOf x y → x ≠ y)
    (joint : body ≠ soul)
    : (body ≠ whole ∧ soul ≠ whole ∧ body ≠ soul) ∧ (∃ x y, partOf x whole ∧ partOf y whole ∧ x ≠ y) := by
  exact ⟨⟨proper _ _ constituents.1,proper _ _ constituents.2,joint⟩,⟨body,soul,constituents.1,constituents.2,joint⟩⟩

/-- ST I. 75.4, co. Flesh and bones in a natural definition. -/
theorem common_matter_can_enter_a_species_definition_without_any_one_individuals_designated_matter_entering_it
    (Person Kind : Type)
    (socrates other : Person)
    (material : Person → Kind)
    (fleshAndBone : Kind → Prop)
    (specific : ∀ p, fleshAndBone (material p))
    (individuated : material socrates ≠ material other)
    : (fleshAndBone (material socrates) ∧ fleshAndBone (material other)) ∧ ¬ (∃ m, (∀ p, material p = m)) := by
  exact ⟨⟨specific _,specific _⟩,fun ⟨m,h⟩ => individuated ((h _).trans (h _).symm)⟩

/-- ST I. 75.4, co. The subject who sees. -/
theorem the_human_who_senses_cannot_be_identical_to_the_soul_alone_when_sensation_belongs_to_the_composite
    (Person Kind : Type)
    (human soul : Person)
    (seeing : Kind)
    (acts : Person → Kind → Prop)
    (perception : acts human seeing)
    (requiresBody : ¬ acts soul seeing)
    : (human ≠ soul ∧ acts human seeing) ∧ ¬ (∀ f, acts human f → acts soul f) := by
  have n := the_subject_of_sensation_is_more_than_the_soul_alone Person Kind human soul seeing acts perception requiresBody
  exact ⟨⟨n,perception⟩,fun all => requiresBody (all _ perception)⟩

/-- ST I. 75.4, ad 1 A name taken from what governs. -/
theorem attributing_a_governors_act_to_the_city_does_not_identify_the_city_with_its_governor
    (Person Kind : Type)
    (ruler city : Person)
    (council actOfCity : Kind)
    (acts : Person → Kind → Prop)
    (both : acts ruler council ∧ acts city council)
    (wholeAlone : acts city actOfCity ∧ ¬ acts ruler actOfCity)
    : (ruler ≠ city ∧ acts ruler council ∧ acts city council) ∧ ¬ (∀ f, acts city f → acts ruler f) := by
  exact ⟨⟨fun e => wholeAlone.2 (e ▸ wholeAlone.1),both⟩,fun all => wholeAlone.2 (all _ wholeAlone.1)⟩

/-- ST I. 75.4, ad 1 Aquinas’s lecture on the Pauline text. -/
theorem calling_the_mind_the_inner_person_does_not_by_itself_supply_an_inner_set_of_bodily_organs
    (Kind : Type)
    (tertullian aquinas : Kind)
    (namesInner attributesOrgans : Kind → Prop)
    (common : namesInner tertullian ∧ namesInner aquinas)
    (interpretations : attributesOrgans tertullian ∧ ¬ attributesOrgans aquinas)
    : (tertullian ≠ aquinas ∧ namesInner aquinas ∧ ¬ attributesOrgans aquinas) ∧ ¬ (∀ r, namesInner r → attributesOrgans r) := by
  exact ⟨⟨fun e => interpretations.2 (e ▸ interpretations.1),common.2,interpretations.2⟩,fun all => interpretations.2 (all _ common.2)⟩

/-- ST I. 75.4, ad 2 Particularity without a complete specific nature. -/
theorem the_separate_souls_individual_subsistence_does_not_make_it_a_complete_human_person_in_aquinass_sense
    (Kind : Type)
    (soul : Kind)
    (separate rational substantial fitted part complete person : Kind → Prop)
    (caseSoul : separate soul ∧ rational soul ∧ substantial soul ∧ fitted soul)
    (designation : ∀ x, fitted x → part x)
    (incomplete : ∀ x, part x → ¬ complete x)
    (criterion : ∀ x, person x → complete x)
    : (substantial soul ∧ part soul ∧ ¬ person soul) ∧ ¬ (∀ x, substantial x → person x) := by
  have h := present_separation_does_not_remove_the_souls_natural_aptitude_for_union_as_a_part Kind soul separate rational substantial fitted part complete person caseSoul designation incomplete criterion
  exact ⟨⟨h.1.2.2,h.2⟩,fun all => h.2.2 (all _ h.1.2.2)⟩

/-- ST I. 75.4, ad 1 The tongue of the rich man and a bodily likeness. -/
theorem the_pain_and_rest_in_luke_can_be_accepted_without_taking_every_bodily_image_as_evidence_of_an_inner_organ
    (Kind Person : Type)
    (dreamer : Kind)
    (rich lazarus : Person)
    (seemsToWalk image isBody : Kind → Prop)
    (pained atRest : Person → Prop)
    (dream : seemsToWalk dreamer)
    (represented : ∀ x, seemsToWalk x → image x)
    (incorporeal : ¬ isBody dreamer)
    (contrast : pained rich ∧ atRest lazarus)
    : (pained rich ∧ atRest lazarus ∧ image dreamer) ∧ ¬ (∀ s, image s → isBody s) := by
  have h := Lombard.the_certain_contrast_of_the_rich_man_and_lazarus_does_not_settle_the_corporeal_interpretation_of_the_images dreamer rich lazarus seemsToWalk image isBody pained atRest dream represented incorporeal contrast.1 contrast.2
  exact ⟨⟨h.1.1,h.1.2,represented _ dream⟩,h.2⟩

end Aquinas.Prima
