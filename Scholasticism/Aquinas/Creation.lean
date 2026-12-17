import Scholasticism.Aquinas.Missions

namespace Aquinas.Prima

/-- ST I.44.1. What has being by participation. -/
theorem participated_existence_has_a_first_source
    (E : Type)
    (god : E)
    (subsistent participated : E → Prop)
    (derives : E → E → Prop)
    (unique : ∀ x, subsistent x → x = god)
    (distinction : ∀ x, subsistent x ∨ participated x)
    (participation : ∀ x, participated x → derives x god)
    : ∀ x, x ≠ god → derives x god := by
  intro x other
  rcases distinction x with own | received
  · exact (other (unique x own)).elim
  · exact participation x received

/-- ST I.44.2. Matter within universal causation. -/
theorem prime_matter_depends_on_the_cause_of_being
    (E F : Type)
    (thing : E)
    (primeMatter : F)
    (constitutes : F → E → Prop)
    (contributesToBeing fromFirstCause : F → Prop)
    (matter : constitutes primeMatter thing)
    (constitution : ∀ f x, constitutes f x → contributesToBeing f)
    (universal : ∀ f, contributesToBeing f → fromFirstCause f)
    : fromFirstCause primeMatter := universal primeMatter (constitution primeMatter thing matter)

/-- ST I.44.3. The exemplars of determinate natures. -/
theorem determinate_forms_have_intelligible_exemplars
    (E F : Type)
    (creature : E → Prop)
    (formOf : E → F)
    (inWisdom : F → Prop)
    (exemplarFor : F → E → Prop)
    (form : ∀ x, creature x → inWisdom (formOf x))
    (imitation : ∀ x f, creature x → f = formOf x → inWisdom f → exemplarFor f x)
    : ∀ x, creature x → ∃ f, inWisdom f ∧ exemplarFor f x := fun x h => ⟨formOf x, form x h, imitation x (formOf x) h rfl (form x h)⟩

/-- ST I.44.4. The good sought in every created perfection. -/
theorem the_divine_good_as_universal_end
    (E F : Type)
    (divineGood : F)
    (creature : E → Prop)
    (ownPerfection : E → F)
    (seeks : E → F → Prop)
    (likeness : F → F → Prop)
    (inclination : ∀ x, creature x → seeks x (ownPerfection x))
    (participation : ∀ x, creature x → likeness (ownPerfection x) divineGood)
    : ∀ x, creature x → ∃ f, seeks x f ∧ likeness f divineGood := fun x h => ⟨ownPerfection x, inclination x h, participation x h⟩

/-- ST I.45.1. What the expression from nothing excludes. -/
theorem creation_presupposes_no_independent_subject
    (E : Type)
    (belongsToBeing produced presupposed : E → Prop)
    (universality : ∀ x, belongsToBeing x → produced x)
    (priorSubject : ∀ x, presupposed x → belongsToBeing x ∧ ¬ produced x)
    : ¬ ∃ x, presupposed x := by
  intro substrate
  obtain ⟨x, hx⟩ := substrate
  have prior := priorSubject x hx
  exact prior.2 (universality x prior.1)

/-- ST I.45.2. The universal producer needs no material gift. -/
theorem making_from_matter_cannot_exhaust_universal_production
    (E : Type)
    (createdThing fromMaterial : E → Prop)
    (independentMaterialFor : E → E → Prop)
    (presupposition : ∀ x, fromMaterial x → ∃ m, independentMaterialFor m x)
    (scope : ∀ m x, createdThing x → ¬ independentMaterialFor m x)
    : ∀ x, createdThing x → ¬ fromMaterial x := by
  intro x h production
  obtain ⟨m, prior⟩ := presupposition x production
  exact scope m x h prior

/-- ST I.45.3. The created relation of dependence. -/
theorem creation_as_a_real_relation_in_the_creature
    (E : Type)
    (creation : E)
    (change dependence presupposesSubject : E → Prop)
    (alternatives : change creation ∨ dependence creation)
    (motion : ∀ x, change x → presupposesSubject x)
    (nothing : ¬ presupposesSubject creation)
    : dependence creation ∧ ¬ change creation := by
  have unmoved : ¬ change creation := fun c => nothing (motion creation c)
  rcases alternatives with c | r
  · exact (unmoved c).elim
  · exact ⟨r, unmoved⟩

/-- ST I.45.4. The subject of creation in the proper sense. -/
theorem what_is_created_properly_and_what_is_concreated
    (E : Type)
    (subsists createdProperly accessory : E → Prop)
    (properBeing : ∀ x, createdProperly x → subsists x)
    (inherent : ∀ x, accessory x → ¬ subsists x)
    : ∀ x, accessory x → ¬ createdProperly x := fun x h created => inherent x h (properBeing x created)

/-- ST I.45.5. Creation as the action of the first cause alone. -/
theorem creation_excludes_an_independently_creating_instrument
    (E F : Type)
    (god : E)
    (creates : E → Prop)
    (principal instrumental : E → Prop)
    (usesSubstrate : E → F → Prop)
    (modes : ∀ a, creates a → principal a ∨ instrumental a)
    (universal : ∀ a, principal a → creates a → a = god)
    (tool : ∀ a, instrumental a → ∃ m, usesSubstrate a m)
    (noMatter : ∀ a m, creates a → ¬ usesSubstrate a m)
    : ∀ a, creates a → a = god := by
  intro a makes
  rcases modes a makes with first | subordinate
  · exact universal a first makes
  · obtain ⟨m, presupposed⟩ := tool a subordinate
    exact (noMatter a m makes presupposed).elim

/-- ST I.45.6. Creation as common divine action. -/
theorem one_creative_principle_common_to_the_persons
    (E F : Type)
    (father son spirit : E)
    (nature : E → F)
    (powerFrom : F → F)
    (creativePower : E → F)
    (unity : nature father = nature son ∧ nature son = nature spirit)
    (action : ∀ p, creativePower p = powerFrom (nature p))
    : creativePower father = creativePower son ∧ creativePower son = creativePower spirit := ⟨(action father).trans ((congrArg powerFrom unity.1).trans (action son).symm), (action son).trans ((congrArg powerFrom unity.2).trans (action spirit).symm)⟩

/-- ST I.45.7. The Trinitarian trace in every creature. -/
theorem substance_form_and_order_as_a_trace
    (E F : Type)
    (creature : E → Prop)
    (substance form endOrder : E → F)
    (fromFirst resemblesWord pointsToLove : F → Prop)
    (origin : ∀ x, creature x → fromFirst (substance x))
    (exemplar : ∀ x, creature x → resemblesWord (form x))
    (finality : ∀ x, creature x → pointsToLove (endOrder x))
    : ∀ x, creature x → ∃ a b c, fromFirst a ∧ resemblesWord b ∧ pointsToLove c := fun x h => ⟨substance x, form x, endOrder x, origin x h, exemplar x h, finality x h⟩

/-- ST I.45.8. Natural generation presupposes creation. -/
theorem natural_generation_presupposes_created_material
    (E F : Type)
    (generation creation : E → Prop)
    (changesMaterial uses : E → F → Prop)
    (natural : ∀ x, generation x → ∃ m, changesMaterial x m)
    (change : ∀ x m, changesMaterial x m → uses x m)
    (scope : ∀ x m, creation x → ¬ uses x m)
    : ∀ x, generation x → ¬ creation x := by
  intro x makes creates
  obtain ⟨m, changeOf⟩ := natural x makes
  exact scope x m creates (change x m changeOf)

/-- ST I.46.1. No demonstration of necessary beginninglessness. -/
theorem beginningless_duration_does_not_follow_necessarily
    (E : Type)
    (willedAlways alwaysExists : E → Prop)
    (dependence : ∀ h, alwaysExists h → willedAlways h)
    (freedom : ∃ h, ¬ willedAlways h)
    : ¬ (∀ h, alwaysExists h) := by
  obtain ⟨h, openChoice⟩ := freedom
  exact fun eternal => openChoice (dependence h (eternal h))

/-- ST I.46.2. The epistemic status of a temporal beginning. -/
theorem the_temporal_beginning_is_received_in_faith
    (E : Type)
    (beginning : E)
    (fromEssence fromNecessaryWill demonstrated revealed : E → Prop)
    (sources : ∀ p, demonstrated p → fromEssence p ∨ fromNecessaryWill p)
    (abstraction : ¬ fromEssence beginning)
    (freedom : ¬ fromNecessaryWill beginning)
    (testimony : revealed beginning)
    : revealed beginning ∧ ¬ demonstrated beginning := by
  refine ⟨testimony, ?_⟩
  intro proof
  rcases sources beginning proof with n | w
  · exact abstraction n
  · exact freedom w

/-- ST I.46.3. Three senses of in the beginning. -/
theorem creation_of_time_excludes_an_earlier_created_time
    (T : Type)
    (beginning : T)
    (earlier : T → T → Prop)
    (createdTime : T → Prop)
    (included : T → Prop)
    (timeIsCreated : ∀ t, createdTime t → included t)
    (first : ∀ t, included t → ¬ earlier t beginning)
    : ¬ ∃ t, createdTime t ∧ earlier t beginning := by
  intro predecessor
  obtain ⟨t, aTime, prior⟩ := predecessor
  exact first t (timeIsCreated t aTime) prior

end Aquinas.Prima
