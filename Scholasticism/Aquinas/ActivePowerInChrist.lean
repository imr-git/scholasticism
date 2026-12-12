import Scholasticism.Aquinas.Creation

namespace Aquinas.ActivePowerInChrist

/-- III.13.1 ad 2–3. Understanding how God creates cannot confer creative
    power on the soul. I.45.5 excludes the soul as either principal or
    instrumental creator, using the absence of a presupposed substrate. -/
theorem understanding_creation_without_the_power_to_create
    {Agent Matter : Type} (god soul : Agent) (understands creates principal instrumental : Agent → Prop)
    (usesMatter : Agent → Matter → Prop) (distinct : soul ≠ god) (understanding : understands soul)
    (modes : ∀ a, creates a → principal a ∨ instrumental a)
    (first : ∀ a, principal a → creates a → a = god)
    (tool : ∀ a, instrumental a → ∃ m, usesMatter a m)
    (creation : ∀ a m, creates a → ¬ usesMatter a m) : understands soul ∧ ¬ creates soul := by
  have onlyGod := Aquinas.Prima.creation_excludes_an_independently_creating_instrument
    Agent Matter god creates principal instrumental usesMatter modes first tool creation
  exact ⟨understanding, fun h => distinct (onlyGod soul h)⟩

/-- III.13.1, answer. Active power follows a nature's form. A possible
    effect outside a form's scope bounds native power, irrespective of the
    predicates personally attributed to the bearer of that nature. -/
theorem an_effect_beyond_the_form_bounds_native_power {Effect : Type}
    (possible inRange native : Effect → Prop) (form : ∀ e, native e → inRange e)
    (beyond : ∃ e, possible e ∧ ¬ inRange e) : ¬ (∀ e, possible e → native e) := by
  obtain ⟨e, real, outside⟩ := beyond
  exact fun all => outside (form e (all e real))

/-- III.13.2. An instrument of the Word effects miracles ordered to the
    Incarnation. To reduce a creature to nothing belongs to the one who
    maintains it in being. No universal control follows for the soul. -/
theorem instrumental_miracles_and_dependence_for_being {Effect Agent : Type}
    (god soul : Agent) (ceasing : Effect) (miracle ordered changes : Effect → Prop)
    (sustains : Agent → Prop) (acts : Agent → Effect → Prop) (distinct : soul ≠ god)
    (instrument : ∀ e, miracle e → ordered e → acts soul e)
    (limit : changes ceasing) (withdraw : ∀ a, acts a ceasing → sustains a)
    (onlyGod : ∀ a, sustains a → a = god) :
    (∀ e, miracle e ∧ ordered e → acts soul e) ∧ ¬ (∀ e, changes e → acts soul e) := by
  exact ⟨fun e h => instrument e h.1 h.2,
    fun universal => distinct (onlyGod soul (withdraw soul (universal ceasing limit)))⟩

/-- III.13.2 ad 2. Every creature's being susceptible of some change from
    a created agent leaves room for a mode of change outside their power. -/
theorem being_mutable_does_not_make_every_change_creaturely :
    ∃ changes : Unit → Bool → Prop, (∀ c, ∃ m, changes c m) ∧
      (∃ m, ∀ c, ¬ changes c m) :=
  ⟨fun _ m => m = true,fun _ => ⟨true,rfl⟩,⟨false,fun _ => Bool.noConfusion⟩⟩

/-- III.13.3. Natural control is proportioned to the body, while the
    Word can employ its united instrument with respect to every disposition.
    The whole range can therefore be attributed in distinct causal respects. -/
theorem the_bodys_dispositions_under_two_causes {D : Type}
    (bodily native throughWord fromWord : D → Prop) (limited : ∃ d, bodily d ∧ ¬ native d)
    (command : ∀ d, bodily d → throughWord d) (principal : ∀ d, throughWord d → fromWord d) :
    (∀ d, bodily d → fromWord d) ∧ (∃ d, bodily d ∧ throughWord d ∧ ¬ native d) := by
  obtain ⟨d, body, outside⟩ := limited
  exact ⟨fun e h => principal e (command e h), d,body,command d body,outside⟩

/-- III.13.3 ad 2. Safeguarding a body's integrity does not imply the
    ability to alter it into whatever shape one wills. -/
theorem preserving_a_condition_does_not_confer_all_transformations :
    ∃ permitted : Bool → Bool → Prop, (∀ state, permitted state state) ∧
      ¬ (∀ first last, permitted first last) :=
  ⟨fun a b => a = b, fun _ => rfl, fun all => Bool.noConfusion (all true false)⟩

/-- III.13.4. Wisdom limits what Christ wills as executable by himself.
    What he wills to accomplish through divine power is executed in an
    instrumental mode. The conclusion quantifies over the disjunction. -/
theorem execution_corresponds_to_the_intended_agent {E : Type}
    (intendOwn intendThroughWord own instrument : E → Prop)
    (wisdom : ∀ e, intendOwn e → own e) (divine : ∀ e, intendThroughWord e → instrument e)
    (resurrection : ∃ e, intendThroughWord e ∧ ¬ own e) :
    (∀ e, intendOwn e ∨ intendThroughWord e → own e ∨ instrument e) ∧
      (∃ e, instrument e ∧ ¬ own e) := by
  obtain ⟨e, intention, beyond⟩ := resurrection
  exact ⟨fun x h => h.elim (fun a => Or.inl (wisdom x a)) (fun a => Or.inr (divine x a)),
    e,divine e intention,beyond⟩

end Aquinas.ActivePowerInChrist
