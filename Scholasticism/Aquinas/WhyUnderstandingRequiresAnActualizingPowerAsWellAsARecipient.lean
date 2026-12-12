import Scholasticism.Aquinas.ThreeSensesOfPassivityAndTheReceptivityOfHumanUnderstanding

namespace Aquinas.Prima

/-- ST I. 79.3, arg. 1 The proposed symmetry of sense and intellect. -/
theorem the_absence_of_an_active_external_sense_would_transfer_to_intellect_if_their_objects_were_already_actual_in_the_same_respect
    (Kind : Type)
    (sense thought : Kind)
    (receptive objectsReady needsAgent : Kind → Prop)
    (powers : receptive sense ∧ receptive thought)
    (senseCase : objectsReady sense ∧ ¬ needsAgent sense)
    (parity : ∀ x y, receptive x → receptive y → objectsReady x → ¬ needsAgent x → ¬ needsAgent y)
    : ¬ needsAgent thought ∧ receptive thought := by
  exact ⟨parity _ _ powers.1 powers.2 senseCase.1 senseCase.2,powers.2⟩

/-- ST I. 79.3, arg. 2 Light and a missing intellectual medium. -/
theorem removing_a_medium_removes_only_the_need_for_an_agent_whose_only_job_is_to_actualize_that_medium
    (Kind : Type)
    (vision thought : Kind)
    (medium actualizer : Kind → Prop)
    (visual : medium vision ∧ actualizer vision)
    (noMedium : ¬ medium thought)
    (onlyRole : ∀ x, actualizer x → medium x)
    : (¬ actualizer thought ∧ actualizer vision) ∧ thought ≠ vision := by
  exact ⟨⟨fun h => noMedium (onlyRole _ h),visual.2⟩,fun e => noMedium (e ▸ visual.1)⟩

/-- ST I. 79.3, arg. 3 The mode of the recipient. -/
theorem the_disposition_of_an_immaterial_receiver_determines_the_mode_of_a_received_form_but_leaves_its_actual_availability_open
    (Kind : Type)
    (ready : Kind)
    (immaterial available receivedImmaterially : Kind → Prop)
    (receiver : immaterial ready)
    (objectMissing : ¬ available ready)
    (conditional : ∀ x, immaterial x → available x → receivedImmaterially x)
    : (immaterial ready ∧ (available ready → receivedImmaterially ready)) ∧ ¬ (∀ x, immaterial x → available x) := by
  exact ⟨⟨receiver,conditional _ receiver⟩,fun all => objectMissing (all _ receiver)⟩

/-- ST I. 79.3, s. c. Becoming and making. -/
theorem aristotles_distinction_of_becoming_and_making_intelligibles_assigns_different_roles_within_one_order_of_knowledge
    (Person Kind : Type)
    (receiving making : Person)
    (receptive productive : Kind)
    (office : Person → Kind)
    (first : office receiving = receptive)
    (second : office making = productive)
    (difference : receptive ≠ productive)
    : (receiving ≠ making ∧ office receiving ≠ office making) ∧ ¬ (∀ p q, office p = office q) := by
  have h : office receiving ≠ office making := fun e => difference (first.symm.trans (e.trans second))
  exact ⟨⟨fun e => h (congrArg office e),h⟩,fun all => h (all _ _)⟩

/-- ST I. 79.3, co. The Platonic alternative considered. -/
theorem separate_forms_already_intelligible_would_remove_the_need_to_abstract_them_while_leaving_a_need_for_the_knowers_illumination_open
    (Person Kind : Type)
    (teacher pupil : Person)
    (form : Kind)
    (conveys : Person → Person → Kind → Prop)
    (intelligible madeIntelligible : Kind → Prop)
    (teaching : conveys teacher pupil form)
    (actual : intelligible form)
    (incompatible : ∀ x, intelligible x → ¬ madeIntelligible x)
    : (conveys teacher pupil form ∧ ¬ madeIntelligible form) ∧ ¬ (∀ x y f, conveys x y f → madeIntelligible f) := by
  have n := incompatible _ actual
  exact ⟨⟨teaching,n⟩,fun all => n (all _ _ _ teaching)⟩

/-- ST I. 79.3, co. Illumination on the side of the knower. -/
theorem illuminating_a_knower_about_an_already_intelligible_form_need_not_be_abstraction_of_that_forms_object
    (Person Kind : Type)
    (teacher pupil : Person)
    (form : Kind)
    (distinguishes apprehends : Person → Kind → Prop)
    (fitted receives : Kind → Person → Prop)
    (intelligible potential : Kind → Prop)
    (articulates : distinguishes teacher form)
    (adapts : ∀ f, distinguishes teacher f → fitted f pupil)
    (offered : receives form pupil)
    (learns : ∀ f x, fitted f x → receives f x → apprehends x f)
    (initial : intelligible form)
    (actual : ∀ f, intelligible f → ¬ potential f)
    : (apprehends pupil form ∧ intelligible form ∧ ¬ potential form) ∧ ¬ (∀ f, apprehends pupil f → potential f) := by
  have h := communicating_an_already_intelligible_teaching_to_another_mind_does_not_make_the_teaching_newly_intelligible_in_itself Person Kind teacher pupil form distinguishes apprehends fitted receives intelligible potential articulates adapts offered learns initial actual
  exact ⟨⟨h.1.1,initial,h.1.2⟩,h.2⟩

/-- ST I. 79.3, co. From embodied forms to actual intelligibility. -/
theorem a_material_nature_understood_in_act_requires_a_principle_abstracting_from_its_individuating_conditions
    (Person Kind : Type)
    (sensoryForm : Kind)
    (potential understood ready : Kind → Prop)
    (abstracts : Person → Kind → Prop)
    (productive : Person → Prop)
    (material : potential sensoryForm ∧ ¬ ready sensoryForm)
    (knowledge : understood sensoryForm)
    (reduction : ∀ f, potential f → understood f → (∃ x, abstracts x f))
    (agency : ∀ x f, abstracts x f → productive x)
    : ((∃ x, productive x ∧ abstracts x sensoryForm) ∧ ¬ ready sensoryForm) ∧ ¬ (∀ f, understood f → ready f) := by
  have h := an_actual_intelligible_requires_an_actualizing_principle Person Kind sensoryForm potential understood abstracts productive material.1 knowledge reduction agency
  exact ⟨⟨h,material.2⟩,fun all => material.2 (all _ knowledge)⟩

/-- ST I. 79.3, ad 1 Three orders of operation. -/
theorem the_actual_sensible_stimulus_and_the_potentially_intelligible_material_form_make_the_two_receptive_powers_asymmetrical
    (Kind : Type)
    (sensible material : Kind)
    (perceptible intelligible needsAbstraction : Kind → Prop)
    (senseCase : perceptible sensible ∧ ¬ needsAbstraction sensible)
    (intellectual : ¬ intelligible material)
    (potential : ∀ x, ¬ intelligible x → needsAbstraction x)
    : (needsAbstraction material ∧ sensible ≠ material) ∧ ¬ (∀ x y, perceptible x → needsAbstraction y → needsAbstraction x) := by
  have h := potential _ intellectual
  exact ⟨⟨h,fun e => senseCase.2 (e ▸ h)⟩,fun all => senseCase.2 (all _ _ senseCase.1 h)⟩

/-- ST I. 79.3, ad 2 Two readings of the light analogy. -/
theorem the_two_accounts_of_light_preserve_its_necessity_for_vision_while_disagreeing_about_what_it_actualizes
    (Kind : Type)
    (first second : Kind)
    (requiresLight colorTarget mediumTarget : Kind → Prop)
    (agreement : requiresLight first ∧ requiresLight second)
    (colored : colorTarget first)
    (transparent : mediumTarget second ∧ ¬ colorTarget second)
    : (requiresLight first ∧ requiresLight second ∧ first ≠ second) ∧ ¬ (∀ r, requiresLight r → colorTarget r) := by
  exact ⟨⟨agreement.1,agreement.2,fun e => transparent.2 (e ▸ colored)⟩,fun all => transparent.2 (all _ agreement.2)⟩

/-- ST I. 79.3, ad 3 Before and after an agent is posited. -/
theorem when_no_already_intelligible_external_source_is_available_an_acquisition_requires_an_actualizer_beyond_the_recipients_disposition
    (Kind : Type)
    (received : Kind)
    (acquired prepared externalSource abstracted : Kind → Prop)
    (knower : prepared received)
    (fact : acquired received)
    (sources : ∀ x, prepared x → acquired x → externalSource x ∨ abstracted x)
    (noSeparate : ¬ externalSource received)
    : (abstracted received ∧ prepared received ∧ ¬ externalSource received) ∧ ¬ (∀ x, prepared x → acquired x → externalSource x) := by
  have h := (sources _ knower fact).resolve_left noSeparate
  exact ⟨⟨h,knower,noSeparate⟩,fun all => noSeparate (all _ knower fact)⟩

end Aquinas.Prima
