import Scholasticism.Aquinas.TheOrderOfCreatedRanksAndTheImmediateCauseOfMatter
import Scholasticism.Lombard.DecalogueAndVeracityArguments

namespace Aquinas.Prima

/-- ST I. 65.4, arg. 1 Which immaterial forms?. -/
theorem the_argument_from_boethius_reaches_an_angelic_source_only_if_the_prior_immaterial_forms_in_his_statement_are_angels
    (Kind : Type)
    (form : Kind)
    (inMatter outsideMatter angel : Kind → Prop)
    (fromForm : Kind → Kind → Prop)
    (material : inMatter form)
    (boethius : ∀ f, inMatter f → (∃ m, outsideMatter m ∧ fromForm f m))
    (interpretation : ∀ m, outsideMatter m → angel m)
    : ∃ m, angel m ∧ fromForm form m := by
  obtain ⟨m,h,d⟩ := boethius _ material
  exact ⟨m,interpretation _ h,d⟩

/-- ST I. 65.4, arg. 2 The scope of the participation premise. -/
theorem reduction_from_participation_to_essence_selects_an_angel_only_if_the_essential_source_of_this_form_is_in_the_angelic_order
    (Kind : Type)
    (body : Kind)
    (participates essential angel : Kind → Prop)
    (derives : Kind → Kind → Prop)
    (material : participates body)
    (reduction : ∀ x, participates x → (∃ e, essential e ∧ derives x e))
    (identification : ∀ e, essential e → derives body e → angel e)
    : ∃ e, essential e ∧ angel e ∧ derives body e := by
  obtain ⟨e,h,d⟩ := reduction _ material
  exact ⟨e,h,identification _ h d,d⟩

/-- ST I. 65.4, arg. 3 Comparing powers of causation. -/
theorem a_higher_power_inherits_a_lower_powers_mode_of_causation_only_by_an_explicit_mode_preserving_comparison
    (Person Kind : Type)
    (spirit star : Person)
    (form : Kind)
    (rank : Person → Nat)
    (canCause infuses : Person → Kind → Prop)
    (celestial : canCause star form)
    (higher : rank star < rank spirit)
    (comparison : ∀ a b x, rank a < rank b → canCause a x → canCause b x)
    : canCause spirit form ∧ ((∀ a x, canCause a x → infuses a x) → infuses spirit form) := by
  have c := comparison _ _ _ higher celestial
  exact ⟨c,fun all => all _ _ c⟩

/-- ST I. 65.4, s. c. Angels and the conditions of growth. -/
theorem created_agents_arranging_antecedent_seeds_lack_the_command_over_matter_which_augustine_assigns_to_the_creator
    (Kind : Type)
    (angelic : Kind)
    (takesSeed : Kind → Kind → Prop)
    (givesAll : Kind → Prop)
    (minister : ∃ s, takesSeed angelic s)
    (atCommand : ∀ act, givesAll act → (∀ s, ¬ takesSeed act s))
    : (∃ s, takesSeed angelic s) ∧ ¬ givesAll angelic := by
  exact ⟨minister,Lombard.seed_mediation_is_not_creation_from_nothing angelic takesSeed givesAll minister atCommand⟩

/-- ST I. 65.4, co. Two accounts of a separate source. -/
theorem a_form_subsisting_as_an_exemplar_and_a_form_existing_in_a_created_intellect_are_distinct_hypotheses_even_when_both_make_it_a_source
    (Kind : Type)
    (platonic avicennian : Kind)
    (priorSource selfSubsists inAnIntellect : Kind → Prop)
    (separate : priorSource platonic ∧ selfSubsists platonic)
    (intelligible : priorSource avicennian ∧ inAnIntellect avicennian)
    (depends : ∀ x, inAnIntellect x → ¬ selfSubsists x)
    : (priorSource platonic ∧ priorSource avicennian) ∧ platonic ≠ avicennian ∧ ¬ (∀ x, priorSource x → selfSubsists x) := by
  have n := depends _ intelligible.2
  exact ⟨⟨separate.1,intelligible.1⟩,fun e => n (e ▸ separate.2),fun all => n (all _ intelligible.1)⟩

/-- ST I. 65.4, co. What the maker brings into being. -/
theorem the_bronze_sphere_can_be_generated_while_its_shape_begins_to_inform_this_bronze_without_being_generated_as_a_separate_subject
    (Kind : Type)
    (sphere shape : Kind)
    (properlyMade subsists inherent before after : Kind → Prop)
    (product : properlyMade sphere)
    (transition : ¬ before shape ∧ after shape)
    (formInMatter : inherent shape)
    (ownBeing : ∀ x, properlyMade x → subsists x)
    (dependence : ∀ x, inherent x → ¬ subsists x)
    : (properlyMade sphere ∧ ¬ properlyMade shape) ∧ (¬ before shape ∧ after shape) ∧ sphere ≠ shape := by
  have n := what_is_created_properly_and_what_is_concreated Kind subsists properlyMade inherent ownBeing dependence shape formInMatter
  exact ⟨⟨product,n⟩,transition,fun e => n (e ▸ product)⟩

/-- ST I. 65.4, co. Fire kindles fire. -/
theorem a_body_can_receive_its_form_through_a_natural_agent_while_a_created_spirit_causes_that_change_by_moving_the_agent
    (Person Kind : Type)
    (spirit flame : Person)
    (shape : Kind)
    (actualizes fromPotency : Person → Kind → Prop)
    (explains : Kind → Prop)
    (moves : Person → Person → Prop)
    (mediates infuses : Person → Kind → Prop)
    (fuel : fromPotency flame shape)
    (generation : ∀ a f, fromPotency a f → actualizes a f)
    (exemplar : ∀ f, (∃ a, actualizes a f) → explains f)
    (moving : moves spirit flame)
    (order : ∀ p a f, moves p a → actualizes a f → mediates p f)
    (manner : ¬ infuses spirit shape)
    : (actualizes flame shape ∧ explains shape) ∧ mediates spirit shape ∧ ¬ (∀ p f, mediates p f → infuses p f) := by
  have h := natural_agents_bring_potential_forms_to_act Person Kind flame shape actualizes fromPotency explains fuel generation exemplar
  have m := order _ _ _ moving h.1
  exact ⟨h,m,fun all => manner (all _ _ m)⟩

/-- ST I. 65.4, co. The command and the first production. -/
theorem the_first_formation_in_genesis_cannot_be_a_motion_from_preexisting_matter_even_though_later_forms_are_induced_by_motion
    (Kind : Type)
    (first later : Kind)
    (forms byChange : Kind → Prop)
    (uses : Kind → Kind → Prop)
    (word : forms first)
    (nothingPrior : ∀ x, ¬ uses first x)
    (motion : ∀ w, byChange w → (∃ x, uses w x))
    (laterWork : forms later ∧ byChange later)
    : (forms first ∧ ¬ byChange first) ∧ (forms later ∧ byChange later) ∧ first ≠ later := by
  have n : ¬ byChange first := by
    intro h
    obtain ⟨x,before⟩ := motion _ h
    exact nothingPrior _ before
  exact ⟨⟨word,n⟩,laterWork,fun e => n (e.symm ▸ laterWork.2)⟩

/-- ST I. 65.4, co. The Word and the concord of parts. -/
theorem attributing_positive_form_and_order_to_the_word_does_not_make_the_idols_claim_to_worship_a_work_of_the_word
    (Kind : Type)
    (idol : Kind)
    (orderedForm fromWord setForWorship disorder warrantsCult : Kind → Prop)
    (shape : orderedForm idol)
    (production : ∀ x, orderedForm x → fromWord x)
    (installation : setForWorship idol)
    (abuse : ∀ x, setForWorship x → disorder x)
    (worship : ∀ x, disorder x → ¬ warrantsCult x)
    : (fromWord idol ∧ disorder idol ∧ ¬ warrantsCult idol) ∧ ¬ (∀ x, fromWord x → warrantsCult x) := by
  have h := Lombard.a_real_artifact_can_come_from_created_matter_while_its_idolatrous_use_is_disordered idol orderedForm fromWord setForWorship disorder shape production installation abuse
  have n := worship _ h.1.2
  exact ⟨⟨h.1.1,h.1.2,n⟩,fun all => n (all _ h.1.1)⟩

/-- ST I. 65.4, ad 1 Exemplar or created mover. -/
theorem two_readings_of_boethiuss_immaterial_forms_can_converge_on_one_visible_effect_while_assigning_different_causal_roles
    (Person Kind : Type)
    (god angel : Person)
    (work : Kind)
    (exemplar movesTo infuses : Person → Kind → Prop)
    (explains : Person → Kind → Prop)
    (divine : exemplar god work)
    (angelic : movesTo angel work)
    (pattern : ∀ a x, exemplar a x → explains a x)
    (motion : ∀ a x, movesTo a x → explains a x)
    (qualification : ¬ infuses angel work)
    : (explains god work ∧ explains angel work) ∧ ¬ (∀ a x, explains a x → infuses a x) := by
  have m := motion _ _ angelic
  exact ⟨⟨pattern _ _ divine,m⟩,fun all => qualification (all _ _ m)⟩

/-- ST I. 65.4, ad 2 What the participated form is traced to. -/
theorem implanting_a_seed_and_moving_it_to_actuality_assign_different_offices_without_requiring_a_subsisting_form_of_the_same_species
    (Person Kind : Type)
    (god angel : Person)
    (seed form : Kind)
    (implants moves : Person → Kind → Prop)
    (potency actual : Kind → Kind → Prop)
    (fromSource : Kind → Person → Prop)
    (endowment : implants god seed ∧ potency seed form)
    (motion : moves angel seed)
    (development : ∀ p s f, moves p s → potency s f → actual s f)
    (sourceRule : ∀ p s f, implants p s → actual s f → fromSource f p)
    : actual seed form ∧ fromSource form god := by
  have h := development _ _ _ motion endowment.2
  exact ⟨h,sourceRule _ _ _ endowment.1 h⟩

/-- ST I. 65.4, ad 3 The same qualification below. -/
theorem a_heavenly_body_can_be_called_a_cause_of_generation_in_the_moving_sense_without_instantiating_infusion
    (Kind : Type)
    (star lower : Kind)
    (movesToGeneration causesForm infusesForm : Kind → Kind → Prop)
    (astronomy : movesToGeneration star lower)
    (natural : ∀ a x, movesToGeneration a x → causesForm a x)
    (manner : ¬ infusesForm star lower)
    : (causesForm star lower ∧ ¬ infusesForm star lower) ∧ ¬ (∀ a x, causesForm a x → infusesForm a x) := by
  have h := natural _ _ astronomy
  exact ⟨⟨h,manner⟩,fun all => manner (all _ _ h)⟩

end Aquinas.Prima
