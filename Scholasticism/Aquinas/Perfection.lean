import Scholasticism.Aquinas.Simplicity

namespace Aquinas.Prima

/-- ST I.4.1. Perfection of the first agent. -/
theorem first_agent_lacks_no_due_actuality
    (F : Type)
    (due actualizable actual : F → Prop)
    (receptivity : ∀ f, due f → ¬ actual f → actualizable f)
    (fullAct : ∀ f, ¬ actualizable f)
    : ∀ f, due f → actual f := fun f h => Classical.byContradiction (fun missing => fullAct f (receptivity f h missing))

/-- ST I.4.2. Pre-existence of perfection in a cause. -/
theorem perfections_present_in_first_cause
    (E F : Type)
    (god : E)
    (creature : E → Prop)
    (causes : E → E → Prop)
    (has eminent : E → F → Prop)
    (first : ∀ x, creature x → causes god x)
    (causalLikeness : ∀ a x f, causes a x → has x f → has a f ∨ eminent a f)
    : ∀ x f, creature x → has x f → has god f ∨ eminent god f := fun x f hx hf => causalLikeness god x f (first x hx) hf

/-- ST I.4.3. Likeness across genera. -/
theorem creature_resembles_by_analogy
    (E : Type)
    (god : E)
    (creature : E → Prop)
    (causes resembles sameGenus : E → E → Prop)
    (first : ∀ x, creature x → causes god x)
    (likeness : ∀ a x, causes a x → resembles x a)
    (transcendence : ∀ x, creature x → ¬ sameGenus x god)
    : ∀ x, creature x → resembles x god ∧ ¬ sameGenus x god := fun x h => ⟨likeness god x (first x h), transcendence x h⟩

/-- ST I.5.1. Good and being in the same reality. -/
theorem convertibility_of_good_and_being
    (E : Type)
    (being actual perfect appetible good : E → Prop)
    (esse : ∀ x, being x ↔ actual x)
    (act : ∀ x, actual x ↔ perfect x)
    (appetite : ∀ x, perfect x ↔ appetible x)
    (account : ∀ x, appetible x ↔ good x)
    : ∀ x, being x ↔ good x := fun x => (esse x).trans ((act x).trans ((appetite x).trans (account x)))

/-- ST I.5.2. Priority in conception. -/
theorem being_conceptually_prior
    (E : Type)
    (being good : E)
    (conceivedBefore : E → E → Prop)
    (firstConceived : E → Prop)
    (intellect : firstConceived being)
    (distinction : good ≠ being)
    (order : ∀ u v, firstConceived u → v ≠ u → conceivedBefore u v)
    : conceivedBefore being good := order being good intellect distinction

/-- ST I.5.3. Goodness insofar as something is. -/
theorem each_being_is_good_as_actual
    (E : Type)
    (being actual perfection appetible : E → Prop)
    (actuality : ∀ x, being x → actual x)
    (attainment : ∀ x, actual x → perfection x)
    (inclination : ∀ x, perfection x → appetible x)
    : ∀ x, being x → perfection x ∧ appetible x := fun x h => ⟨attainment x (actuality x h), inclination x (attainment x (actuality x h))⟩

/-- ST I.5.4. Two orders of causality. -/
theorem end_first_in_causing_form_first_in_effect
    (E : Type)
    (endTerm action form : E)
    (priorInCausing priorInEffect : E → E → Prop)
    (purpose : priorInCausing endTerm action)
    (production : priorInCausing action form)
    (order : ∀ a b c, priorInCausing a b → priorInCausing b c → priorInCausing a c)
    (reverseOrder : ∀ a b, priorInCausing a b → priorInEffect b a)
    : priorInCausing endTerm form ∧ priorInEffect form endTerm := by
  have priority := order endTerm action form purpose production
  exact ⟨priority, reverseOrder endTerm form priority⟩

/-- ST I.5.5. Mode, species and order. -/
theorem mode_species_and_order
    (E : Type)
    (good complete form measure inclination : E → Prop)
    (perfection : ∀ x, good x → complete x)
    (integrity : ∀ x, complete x → form x)
    (prerequisites : ∀ x, form x → measure x)
    (consequence : ∀ x, form x → inclination x)
    : ∀ x, good x → measure x ∧ form x ∧ inclination x := by
  intro x hx
  have f := integrity x (perfection x hx)
  exact ⟨prerequisites x f, f, consequence x f⟩

/-- ST I.5.6. Three respects of desire. -/
theorem three_terminations_of_appetite
    (E : Type)
    (good intermediate final sought rest : E → Prop)
    (division : ∀ x, good x → intermediate x ∨ final x)
    (twoEnds : ∀ x, final x → sought x ∨ rest x)
    : ∀ x, good x → intermediate x ∨ sought x ∨ rest x := by
  intro x hx
  cases division x hx with
  | inl means => exact Or.inl means
  | inr goal => exact Or.inr (twoEnds x goal)

/-- ST I.6.1. Desire for the likeness of the agent. -/
theorem first_cause_desired_in_its_likeness
    (E F : Type)
    (god : E)
    (creature : E → Prop)
    (nurtures : E → E → Prop)
    (completion : E → F)
    (likeness : F → E → Prop)
    (desired : E → F → Prop)
    (first : ∀ x, creature x → nurtures god x)
    (resemblesAgent : ∀ a x, nurtures a x → likeness (completion x) a)
    (appetite : ∀ x, creature x → desired x (completion x))
    : ∀ x, creature x → ∃ f, desired x f ∧ likeness f god := fun x hx => ⟨completion x, appetite x hx, resemblesAgent god x (first x hx)⟩

/-- ST I.6.2. Supreme goodness without restriction of genus. -/
theorem supreme_good_exceeds_created_modes
    (E F : Type)
    (god : E)
    (creature : E → Prop)
    (good : E → F → Prop)
    (communicates surpasses : E → E → F → Prop)
    (sharesGenus : E → E → Prop)
    (source : ∀ x f, creature x → good x f → communicates god x f)
    (beyond : ∀ x, creature x → ¬ sharesGenus god x)
    (eminent : ∀ a x f, communicates a x f → ¬ sharesGenus a x → surpasses a x f)
    : ∀ x f, creature x → good x f → surpasses god x f := fun x f hx hg => eminent god x f (source x f hx hg) (beyond x hx)

/-- ST I.6.3. Three constituents of goodness by essence. -/
theorem essential_goodness_is_unique
    (E : Type)
    (god : E)
    (subsistentBeing essentialPowers ownEnd : E → Prop)
    (being : subsistentBeing god)
    (powers : essentialPowers god)
    (endInSelf : ownEnd god)
    (received : ∀ x, x ≠ god → ¬ subsistentBeing x)
    : ∀ x, (subsistentBeing x ∧ essentialPowers x ∧ ownEnd x) ↔ x = god := by
  intro x
  constructor
  · intro full
    exact Classical.byContradiction (fun other => received x other full.1)
  · intro equal
    exact equal ▸ ⟨being, powers, endInSelf⟩

/-- ST I.6.4. One source and many intrinsic goods. -/
theorem one_source_many_intrinsic_goods
    (E F : Type)
    (god : E)
    (creature : E → Prop)
    (form : E → F)
    (exemplifies fromAgent toward : F → E → Prop)
    (inherent : F → E → Prop)
    (source : ∀ x, creature x → exemplifies (form x) god ∧ fromAgent (form x) god ∧ toward (form x) god)
    (intrinsic : ∀ x, creature x → inherent (form x) x)
    : ∀ x, creature x → ∃ f, inherent f x ∧ exemplifies f god ∧ fromAgent f god ∧ toward f god := fun x hx => ⟨form x, intrinsic x hx, source x hx⟩

end Aquinas.Prima
