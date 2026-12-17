import Scholasticism.Aquinas.CorruptionPersistenceAndWhatGodActuallyConserves

namespace Aquinas.Prima

/-- ST I. 105.1, arg. 1 How far like produces like. -/
theorem the_inference_from_like_generation_to_an_embodied_generator_requires_the_material_mode_of_likeness_to_cover_all_causes
    (Agent : Type)
    (god parent : Agent)
    (produces materialForm : Agent → Prop)
    (separate : ¬ materialForm god)
    (biological : produces parent)
    (rule : ∀ a, produces a → materialForm a)
    : ¬ produces god ∧ materialForm parent := by
  exact ⟨fun h => separate (rule _ h),rule _ biological⟩

/-- ST I. 105.1, arg. 2 A universal judgment and a particular act. -/
theorem a_general_practical_rule_requires_an_identification_of_this_case_before_it_determines_which_material_effect_to_produce
    (Agent Object : Type)
    (thinker : Agent)
    (item : Object)
    (generalJudgment : Agent → Prop)
    (knowsCase determines : Agent → Object → Prop)
    (universal : generalJudgment thinker)
    (concrete : knowsCase thinker item)
    (applies : ∀ a x, generalJudgment a → knowsCase a x → determines a x)
    : (generalJudgment thinker ∧ knowsCase thinker item) ∧ determines thinker item := by
  exact ⟨⟨universal,concrete⟩,applies _ _ universal concrete⟩

/-- ST I. 105.1, arg. 3 Does a determinate effect belong exclusively to a particular cause?. -/
theorem assigning_a_particular_form_to_a_secondary_cause_excludes_a_first_cause_only_if_both_cannot_cause_under_different_descriptions
    (Source Form : Type)
    (first secondary : Source)
    (thisForm : Form)
    (assignedBy : Source → Source → Form → Prop)
    (makes able : Source → Form → Prop)
    (assignment : assignedBy first secondary thisForm)
    (subordinate : makes secondary thisForm)
    (origin : ∀ a b f, assignedBy a b f → able a f)
    : (makes secondary thisForm ∧ able first thisForm) ∧ ¬ (∀ a b f, assignedBy a b f → ¬ able a f) := by
  have h := origin _ _ _ assignment
  exact ⟨⟨subordinate,h⟩,fun all => all _ _ _ assignment h⟩

/-- ST I. 105.1, s. c. Genesis and the first human body. -/
theorem the_formation_of_the_first_human_from_earth_gives_a_case_without_a_preceding_human_generator
    (Thing : Type)
    (adam earth : Thing)
    (formedFrom priorOfKind : Thing → Thing → Prop)
    (generated directlyFormed : Thing → Prop)
    (text : formedFrom adam earth)
    (options : generated adam ∨ directlyFormed adam)
    (descent : ∀ b, generated b → (∃ p, priorOfKind p b))
    (first : ∀ p, ¬ priorOfKind p adam)
    : formedFrom adam earth ∧ directlyFormed adam ∧ ¬ generated adam := by
  have d := the_first_human_body_lacks_a_prior_human_generator Thing adam generated directlyFormed priorOfKind options descent first
  exact ⟨text,d,fun h => (descent _ h).elim (fun p e => first p e)⟩

/-- ST I. 105.1, co. From creation of matter to its actualization. -/
theorem the_producer_of_the_material_principle_can_actualize_a_passive_potency_within_the_scope_of_its_power
    (Agent Matter : Type)
    (god : Agent)
    (material : Matter)
    (produces governs able : Agent → Matter → Prop)
    (creation : produces god material)
    (reach : ∀ a m, produces a m → governs a m)
    (act : ∀ a m, governs a m → able a m)
    : governs god material ∧ able god material := by
  have h := the_creator_can_actualize_the_passive_potency_of_matter Agent Matter god material produces governs able creation reach act
  exact ⟨reach _ _ creation,h⟩

/-- ST I. 105.1, ad 1 Two senses of causal likeness. -/
theorem power_over_a_form_and_matter_and_likeness_in_species_supply_distinct_grounds_for_a_cause_to_produce_a_composite
    (Agent : Type)
    (parent god : Agent)
    (sameSpecies containsPower canGiveForm : Agent → Prop)
    (kind : sameSpecies parent)
    (distinct : ¬ sameSpecies god)
    (full : containsPower god)
    (univocal : ∀ a, sameSpecies a → canGiveForm a)
    (virtualCause : ∀ a, containsPower a → canGiveForm a)
    : (canGiveForm parent ∧ canGiveForm god) ∧ ¬ (∀ a, canGiveForm a → sameSpecies a) := by
  have h := virtualCause _ full
  exact ⟨⟨univocal _ kind,h⟩,fun all => distinct (all _ h)⟩

/-- ST I. 105.1, ad 1 The limit of angelic work. -/
theorem an_angel_can_apply_bodily_seeds_without_having_power_over_the_origin_of_the_material_principles_employed
    (Act Seed : Type)
    (parent farming angel : Act)
    (uses : Act → Seed → Prop)
    (helps creates : Act → Prop)
    (p : ∃ s, uses parent s)
    (f : ∃ s, uses farming s)
    (a : ∃ s, uses angel s)
    (work : ∀ x s, uses x s → helps x)
    (exNihilo : ∀ x, creates x → (∀ s, ¬ uses x s))
    : (helps angel ∧ ¬ creates angel) ∧ ¬ (∀ x, helps x → creates x) := by
  have h := Lombard.the_parent_the_farmer_and_the_angel_can_supply_conditions_for_growth_without_creating_the_principles_they_use parent farming angel uses helps creates p f a work exNihilo
  exact h.2.2

/-- ST I. 105.1, ad 2 Why the divine cause can determine a particular effect. -/
theorem knowledge_of_the_two_proper_formal_ratios_allows_the_universal_intellect_to_choose_between_determinate_effects
    (Form : Type)
    (first other : Form)
    (understood chosen impressed : Form → Prop)
    (knowledge : understood first ∧ understood other)
    (choice : chosen first ∧ ¬ chosen other)
    (work : ∀ f, understood f → chosen f → impressed f)
    : (understood other ∧ ¬ chosen other) ∧ impressed first ∧ first ≠ other := by
  exact ⟨⟨knowledge.2,choice.2⟩,work _ knowledge.1 choice.1,fun e => choice.2 (e ▸ choice.1)⟩

/-- ST I. 105.1, ad 3 Who determines the secondary cause?. -/
theorem giving_a_secondary_agent_its_determinate_power_and_possessing_adequate_power_over_the_same_effect_leave_no_exclusive_secondary_domain
    (Agent Form : Type)
    (maker minister : Agent)
    (shape : Form)
    (appoints : Agent → Agent → Form → Prop)
    (able : Agent → Form → Prop)
    (office : appoints maker minister shape)
    (assignment : ∀ x y f, appoints x y f → able y f)
    (adequacy : ∀ x y f, appoints x y f → able x f)
    : (able maker shape ∧ able minister shape) ∧ ¬ (∀ x y f, appoints x y f → ¬ able x f) := by
  have h := adequacy _ _ _ office
  exact ⟨⟨h,assignment _ _ _ office⟩,fun all => all _ _ _ office h⟩

end Aquinas.Prima
