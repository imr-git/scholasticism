import Scholasticism.Aquinas.RememberingSorrowWithJoyAndKnowingAnActOfWill

namespace Aquinas.Prima

/-- ST I. 88.1, arg. 1 Augustine’s contrast between sense and mind. -/
theorem the_minds_way_of_reaching_an_incorporeal_object_does_not_by_itself_range_over_every_incorporeal_object
    (Object : Type)
    (mind angel : Object)
    (incorporeal reached : Object → Prop)
    (own : incorporeal mind ∧ reached mind)
    (other : incorporeal angel ∧ ¬ reached angel)
    : (∃ x, incorporeal x ∧ reached x) ∧ ¬ (∀ x, incorporeal x → reached x) ∧ mind ≠ angel := by
  exact ⟨⟨mind,own⟩,fun all => other.2 (all _ other.1),fun e => other.2 (e ▸ own.2)⟩

/-- ST I. 88.1, arg. 2 Two senses of likeness. -/
theorem resemblance_in_being_immaterial_does_not_supply_a_representing_form_of_every_immaterial_object
    (Object : Type)
    (stone angel : Object)
    (sharesImmateriality represented : Object → Prop)
    (sharedNature : sharesImmateriality angel ∧ ¬ sharesImmateriality stone)
    (access : represented stone ∧ ¬ represented angel)
    : ¬ (∀ x, sharesImmateriality x → represented x) ∧ ¬ (∀ x, represented x → sharesImmateriality x) := by
  exact ⟨fun all => access.2 (all _ sharedNature.1),fun all => sharedNature.2 (all _ access.1)⟩

/-- ST I. 88.1, arg. 3 The object that is intelligible in itself. -/
theorem freedom_from_organic_damage_does_not_supply_every_proportion_needed_for_intellectual_reception
    (Object : Type)
    (superior : Object)
    (damages proportioned directlyGrasped : Object → Prop)
    (safety : ¬ damages superior)
    (mismatch : ¬ proportioned superior)
    (need : ∀ x, directlyGrasped x → proportioned x)
    : (¬ damages superior ∧ ¬ directlyGrasped superior) ∧ ¬ (∀ x, ¬ damages x → directlyGrasped x) := by
  have h := fun access => mismatch (need _ access)
  exact ⟨⟨safety,h⟩,fun all => h (all _ safety)⟩

/-- ST I. 88.1, arg. 4 The appeal to nature’s purpose. -/
theorem an_intrinsically_intelligible_object_can_have_a_knower_even_if_this_human_does_not_grasp_it
    (Being : Type)
    (human spirit : Being)
    (knows : Being → Being → Prop)
    (selfCase : knows spirit spirit)
    (humanCase : ¬ knows human spirit)
    : (∃ x, knows x spirit) ∧ ¬ (∀ s, (∃ x, knows x s) → knows human s) := by
  exact ⟨⟨spirit,selfCase⟩,fun law => humanCase (law _ ⟨spirit,selfCase⟩)⟩

/-- ST I. 88.1, arg. 5 Higher and lower bodies. -/
theorem one_sensory_mechanism_can_reach_two_classes_of_bodies_without_an_image_for_every_intelligible
    (Object : Type)
    (earth sky spirit : Object)
    (visible affectsEye imaged knownByAbstraction : Object → Prop)
    (bodies : affectsEye earth ∧ affectsEye sky)
    (sense : ∀ x, affectsEye x → visible x)
    (absence : ¬ imaged spirit)
    (abstraction : ∀ x, knownByAbstraction x → imaged x)
    : (visible earth ∧ visible sky) ∧ ¬ knownByAbstraction spirit := by
  exact ⟨⟨sense _ bodies.1,sense _ bodies.2⟩,fun h => absence (abstraction _ h)⟩

/-- ST I. 88.1, s. c. Wisdom’s prayer and the angels of the little ones. -/
theorem the_heavenly_location_in_matthew_supplies_the_subject_to_which_aquinas_applies_wisdoms_question
    (Being : Type)
    (angel : Being)
    (heavenly seenByUnaidedInquiry seesFather : Being → Prop)
    (matthew : heavenly angel ∧ seesFather angel)
    (wisdomReading : ∀ x, heavenly x → ¬ seenByUnaidedInquiry x)
    : (seesFather angel ∧ ¬ seenByUnaidedInquiry angel) ∧ ¬ (∀ x, seesFather x → seenByUnaidedInquiry x) := by
  have h := wisdomReading _ matthew.1
  exact ⟨⟨matthew.2,h⟩,fun all => h (all _ matthew.2)⟩

/-- ST I. 88.1, co. Which objects the embodied intellect can first grasp. -/
theorem the_requirement_of_a_phantasm_limits_the_direct_knowledge_of_subsistent_forms_in_the_embodied_state
    (Object : Type)
    (angel : Object)
    (direct abstractable separate : Object → Prop)
    (scope : ∀ x, direct x → abstractable x)
    (separateCase : separate angel)
    (excluded : ∀ x, separate x → ¬ abstractable x)
    : ¬ direct angel ∧ ¬ (∀ x, separate x → direct x) := by
  have h := present_natural_cognition_does_not_grasp_a_separate_essence_directly Object angel direct abstractable separate scope separateCase excluded
  exact ⟨h,fun all => h (all _ separateCase)⟩

/-- ST I. 88.1, co. The proposed progression to conjunction. -/
theorem averroess_partial_and_complete_conjunction_depend_on_different_quantifiers_over_theoretical_intelligibles
    (Intelligible : Type)
    (achieved outstanding : Intelligible)
    (realized : Intelligible → Prop)
    (complete partialUnion : Prop)
    (levels : realized achieved ∧ ¬ realized outstanding)
    (partialRule : (∃ x, realized x) → partialUnion)
    (completeness : complete → (∀ x, realized x))
    : partialUnion ∧ ¬ complete ∧ achieved ≠ outstanding := by
  exact ⟨partialRule ⟨achieved,levels.1⟩,fun h => levels.2 (completeness h _),fun e => levels.2 (e ▸ levels.1)⟩

/-- ST I. 88.1, co. The saw, its user, and the light in the eye. -/
theorem joint_contribution_to_an_inference_does_not_identify_an_intelligible_premise_as_a_literal_tool
    (Factor Result : Type)
    (premise agent : Factor)
    (conclusion : Result)
    (contributes : Factor → Result → Prop)
    (literalTool : Factor → Prop)
    (cooperation : contributes premise conclusion ∧ contributes agent conclusion)
    (qualification : ¬ literalTool premise)
    : (contributes premise conclusion ∧ contributes agent conclusion) ∧ ¬ (∀ f, contributes f conclusion → literalTool f) := by
  exact ⟨cooperation,fun all => qualification (all _ cooperation.1)⟩

/-- ST I. 88.1, co. Averroes on two works of Alexander. -/
theorem attributing_the_act_to_the_person_on_both_accounts_leaves_open_its_attribution_to_the_possible_intellect
    (Account : Type)
    (first second : Account)
    (personByAgent possibleByAgent : Account → Prop)
    (both : personByAgent first ∧ personByAgent second)
    (different : possibleByAgent first ∧ ¬ possibleByAgent second)
    : (personByAgent first ∧ personByAgent second) ∧ first ≠ second ∧ ¬ (∀ h, personByAgent h → possibleByAgent h) := by
  exact ⟨both,fun eq => different.2 (eq ▸ different.1),fun same => different.2 (same _ both.2)⟩

/-- ST I. 88.1, co. A first objection concerning the thinker. -/
theorem formal_attribution_of_this_persons_thinking_requires_a_principle_informing_that_person
    (Being Act : Type)
    (person principle externalAgent : Being)
    (thinking : Act)
    (acts : Being → Act → Prop)
    (firstBy : Being → Act → Being)
    (informs : Being → Being → Prop)
    (exercise : acts person thinking)
    (source : firstBy person thinking = principle)
    (actualization : ∀ x t, acts x t → informs (firstBy x t) x)
    (separation : ¬ informs externalAgent person)
    : informs principle person ∧ principle ≠ externalAgent := by
  have h := the_first_principle_of_this_persons_thinking_informs_the_same_subject_to_which_the_act_is_attributed Being Act person principle thinking acts firstBy informs exercise source actualization
  exact ⟨h.2,fun e => separation (e ▸ h.2)⟩

/-- ST I. 88.1, co. A second objection from illumination. -/
theorem seeing_by_the_suns_light_does_not_give_the_observer_the_suns_own_operation
    (Agent : Type)
    (eye sun : Agent)
    (receivesLight seesColours exercisesSolarPower : Agent → Prop)
    (illumination : receivesLight eye)
    (sight : ∀ x, receivesLight x → seesColours x)
    (operation : exercisesSolarPower sun ∧ ¬ exercisesSolarPower eye)
    : (seesColours eye ∧ ¬ exercisesSolarPower eye) ∧ eye ≠ sun ∧ ¬ (∀ x, receivesLight x → exercisesSolarPower x) := by
  exact ⟨⟨sight _ illumination,operation.2⟩,fun e => operation.2 (e.symm ▸ operation.1),fun all => operation.2 (all _ illumination)⟩

/-- ST I. 88.1, co. A third objection about the range of the power. -/
theorem every_material_intelligible_may_be_known_while_an_object_of_the_separate_agents_full_power_remains_outside_that_class
    (Object : Type)
    (separate : Object)
    (material inWiderRange acquired : Object → Prop)
    (completion : ∀ x, material x → acquired x)
    (gap : inWiderRange separate ∧ ¬ acquired separate)
    : (∀ x, material x → acquired x) ∧ ¬ material separate ∧ ¬ (∀ x, inWiderRange x → acquired x) := by
  exact ⟨completion,fun h => gap.2 (completion _ h),fun all => gap.2 (all _ gap.1)⟩

/-- ST I. 88.1, co. A fourth objection from the people able to be happy. -/
theorem a_human_end_available_to_each_person_capable_of_virtue_cannot_require_an_unattainable_complete_natural_science_for_one_of_them
    (Human : Type)
    (learner : Human)
    (capableOfVirtue canBeHappy canKnowAllMaterial : Human → Prop)
    (eligible : capableOfVirtue learner)
    (commonEnd : ∀ p, capableOfVirtue p → canBeHappy p)
    (limitCase : ¬ canKnowAllMaterial learner)
    : canBeHappy learner ∧ ¬ (∀ p, canBeHappy p → canKnowAllMaterial p) := by
  have h := commonEnd _ eligible
  exact ⟨h,fun all => limitCase (all _ h)⟩

/-- ST I. 88.1, co. A fifth objection from the exercise of wisdom. -/
theorem aristotles_account_of_happiness_from_excellent_contemplation_requires_an_extra_premise_for_the_claim_of_conjunction
    (Act : Type)
    (contemplation : Act)
    (wise excellent happyActivity completeConjunction : Act → Prop)
    (virtue : wise contemplation ∧ excellent contemplation)
    (account : ∀ a, wise a → excellent a → happyActivity a)
    (distinction : ¬ completeConjunction contemplation)
    : happyActivity contemplation ∧ ¬ (∀ a, happyActivity a → completeConjunction a) := by
  have h := account _ virtue.1 virtue.2
  exact ⟨h,fun all => distinction (all _ h)⟩

/-- ST I. 88.1, co. A sixth objection from abstraction. -/
theorem the_agent_and_the_possible_intellect_have_one_range_under_active_and_receptive_descriptions
    (Object : Type)
    (angel : Object)
    (images madeActual received : Object → Prop)
    (scope : ∀ x, madeActual x → images x)
    (correspondence : ∀ x, received x → madeActual x)
    (imageless : ¬ images angel)
    : ¬ madeActual angel ∧ ¬ received angel := by
  have h := fun actual => imageless (scope _ actual)
  exact ⟨h,fun present => h (correspondence _ present)⟩

/-- ST I. 88.1, ad 1 What we can learn from self-knowledge. -/
theorem knowing_an_incorporeal_mind_as_oneself_does_not_determine_every_other_separate_substance_in_its_own_species
    (Model Form : Type)
    (first second : Model)
    (selfAccount angelAccount : Model → Form)
    (common : selfAccount first = selfAccount second)
    (discrepancy : angelAccount first ≠ angelAccount second)
    : ¬ (∃ f : Form → Form, ∀ m, f (selfAccount m) = angelAccount m) := by
  rintro ⟨f,h⟩
  exact discrepancy ((h _).symm.trans ((congrArg f common).trans (h _)))

/-- ST I. 88.1, ad 2 The comparison with Empedocles. -/
theorem possessing_a_representative_likeness_of_a_stone_does_not_make_the_mind_naturally_a_stone
    (Object : Type)
    (stone angel : Object)
    (likeInNature hasRepresentation knows : Object → Prop)
    (stoneCase : hasRepresentation stone ∧ ¬ likeInNature stone)
    (angelCase : likeInNature angel ∧ ¬ hasRepresentation angel)
    (route : ∀ x, hasRepresentation x → knows x)
    : (knows stone ∧ ¬ likeInNature stone) ∧ ¬ (∀ x, likeInNature x → hasRepresentation x) := by
  exact ⟨⟨route _ stoneCase.1,stoneCase.2⟩,fun all => angelCase.2 (all _ angelCase.1)⟩

/-- ST I. 88.1, ad 3 Two impediments to reception. -/
theorem excluding_damage_leaves_open_failure_of_the_proportion_between_an_object_and_a_receptive_power
    (canReceive proportion damage : Prop)
    (necessary : canReceive → proportion)
    (limitCase : ¬ proportion)
    (unharmed : ¬ damage)
    : ¬ canReceive ∧ ¬ damage ∧ ¬ (¬ damage → canReceive) := by
  have h := fun yes => limitCase (necessary yes)
  exact ⟨h,unharmed,fun rule => h (rule unharmed)⟩

/-- ST I. 88.1, ad 4 Two answers to the charge of futility. -/
theorem a_separate_knowers_own_end_can_be_fulfilled_without_humans_knowing_its_essence
    (Being : Type)
    (spirit human : Being)
    (knows : Being → Being → Prop)
    (realizesEnd futile : Being → Prop)
    (own : knows spirit spirit)
    (externalCase : ¬ knows human spirit)
    (achieved : realizesEnd spirit)
    (frustration : ∀ s, futile s → ¬ realizesEnd s)
    : (∃ k, knows k spirit) ∧ ¬ futile spirit ∧ ¬ (∀ s, ¬ knows human s → futile s) := by
  have h := fun waste => frustration _ waste achieved
  exact ⟨⟨spirit,own⟩,h,fun law => h (law _ externalCase)⟩

/-- ST I. 88.1, ad 5 Why the analogy with sight ends. -/
theorem sharing_the_mechanism_of_sight_for_heavenly_and_terrestrial_bodies_does_not_supply_a_phantasm_for_an_angel
    (Object : Type)
    (sun stone angel : Object)
    (affectsEye hasPhantasm abstracted : Object → Prop)
    (celestial : affectsEye sun)
    (terrestrial : affectsEye stone ∧ hasPhantasm stone)
    (separate : ¬ hasPhantasm angel)
    (requirement : ∀ x, abstracted x → hasPhantasm x)
    : (affectsEye sun ∧ affectsEye stone) ∧ ¬ abstracted angel ∧ stone ≠ angel := by
  exact ⟨⟨celestial,terrestrial.1⟩,fun h => separate (requirement _ h),fun e => separate (e ▸ terrestrial.2)⟩

end Aquinas.Prima
