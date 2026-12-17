import Scholasticism.Aquinas.MatterAndSubsistence

namespace Aquinas.GenusAndAccident

/-- I.3.5 s.c. A genus is prior in the order of understanding to what
    it contains. The contrary authority uses primacy even in that order. -/
theorem priority_in_understanding_excludes_a_genus_for_the_absolute_first {T : Type}
    (g : T) (genusOf conceptuallyPrior : T → T → Prop)
    (priority : ∀ a x, genusOf a x → conceptuallyPrior a x) (first : ¬ ∃ a, conceptuallyPrior a g) :
    ¬ ∃ a, genusOf a g := fun ⟨a, h⟩ => first ⟨a, priority a g h⟩

/-- I.3.5 co., second proof. A specific difference must fall outside
    the account of its genus but must itself be a being. No difference
    can play this part for being as such. -/
theorem being_as_such_cannot_supply_a_genus_with_an_external_difference {D : Type}
    (isDifference isBeing : D → Prop) (beingIsGenus : Prop)
    (outside : beingIsGenus → ∃ d, isDifference d ∧ ¬ isBeing d)
    (realDifference : ∀ d, isDifference d → isBeing d) : ¬ beingIsGenus := by
  rintro h
  obtain ⟨d, hd, excluded⟩ := outside h
  exact excluded (realDifference d hd)

/-- I.3.5 co., third proof and ad 1. The categorial sense of substance
    adds a condition to subsistence: the subsisting essence has a distinct
    act of being. Reuse the result of I.3.4 to rule out this sense. -/
theorem subsistence_alone_does_not_put_god_in_the_category_of_substance {E : Type}
    (essence being : E) (receptive potential : E → Prop) (genusMember subsists : Prop)
    (act : essence ≠ being → receptive essence) (reception : ∀ e, receptive e → potential e)
    (pure : ¬ potential essence) (genericMode : genusMember → essence ≠ being)
    (selfSubsists : subsists) : subsists ∧ ¬ genusMember :=
  ⟨selfSubsists, fun h => genericMode h (Aquinas.MatterAndSubsistence.pure_act_excludes_an_essence_receptive_of_a_distinct_act_of_being
    essence being receptive potential act reception pure)⟩

/-- I.3.5 co., consequence. Without a genus there is no essential
    definition by genus and difference, hence no demonstration whose
    middle is such a definition. The previously established route from
    effects can coexist with these exclusions. -/
theorem the_absence_of_a_generic_definition_leaves_the_route_from_effects_open
    (generic definition essentialProof effectProof : Prop) (outside : ¬ generic)
    (requiresGenus : definition → generic) (middle : essentialProof → definition) (fromEffect : effectProof) :
    ¬ definition ∧ ¬ essentialProof ∧ effectProof :=
  ⟨fun d => outside (requiresGenus d), fun h => outside (requiresGenus (middle h)), fromEffect⟩

/-- I.3.5 arg. 2 and ad 2. A proportionate measure has a common genus
    with its measured object. The exemplary measure of participated
    being can order things without sharing that genus. -/
theorem exemplary_measure_does_not_imply_a_common_genus {T : Type}
    (g creature : T) (exemplar proportionate sameGenus measure : T → T → Prop)
    (ground : exemplar g creature) (exemplary : ∀ a b, exemplar a b → measure a b)
    (homogeneous : ∀ a b, proportionate a b → sameGenus a b) (apart : ¬ sameGenus g creature) :
    measure g creature ∧ ¬ proportionate g creature ∧ ¬ (∀ a b, measure a b → sameGenus a b) :=
  ⟨exemplary _ _ ground, fun h => apart (homogeneous _ _ h), fun all => apart (all _ _ (exemplary _ _ ground))⟩

/-- I.3.6 arg. 1 and ad 1. The predicate wisdom can apply analogically
    to both subjects while only the creature receives it as an accident. -/
theorem shared_predication_of_wisdom_leaves_its_mode_of_being_open :
    ∃ (wise receivesAsAccident : Bool → Prop), wise true ∧ wise false ∧
      receivesAsAccident false ∧ ¬ receivesAsAccident true :=
  ⟨fun _ => True, fun x => x = false, True.intro, True.intro, rfl, Bool.noConfusion⟩

/-- I.3.6 s.c. On Boethius's account of simple form, reception as a
    subject is impossible. This blocks any inhering accident. -/
theorem an_inhering_accident_requires_a_subject_capable_of_receiving_it {T A : Type}
    (g : T) (inheres : A → T → Prop) (subject simpleForm : T → Prop)
    (form : simpleForm g) (boethius : ∀ x, simpleForm x → ¬ subject x)
    (reception : ∀ a x, inheres a x → subject x) : ¬ ∃ a, inheres a g :=
  fun ⟨a, h⟩ => boethius g form (reception a g h)

/-- I.3.6 co., second proof. A bearer of heat may be white. Under
    Boethius's principle what is being itself cannot acquire an extraneous
    addition. Identity transfers that exclusion to the divine subsistent. -/
theorem what_is_its_act_of_being_excludes_an_extraneous_addition {T A : Type}
    (g being : T) (added : A → T → Prop) (identity : g = being)
    (cannotReceive : ∀ a, ¬ added a being) : ¬ ∃ a, added a g :=
  fun ⟨a, h⟩ => cannotReceive a (identity ▸ h)

/-- I.3.6 co., third proof. An ordinary accident presupposes what is
    prior per se. A proper accident would require causation from principles
    of its subject. Both alternatives conflict with absolute primacy. -/
theorem proper_accidents_also_require_an_explanatory_source {T A : Type}
    (g : T) (accident proper : A → Prop) (prior causesIn : T → T → Prop)
    (ordinary : ∀ a, accident a → ¬ proper a → ∃ x, prior x g)
    (fromPrinciples : ∀ a, accident a → proper a → ∃ x, causesIn x g)
    (first : ¬ ∃ x, prior x g) (uncaused : ¬ ∃ x, causesIn x g) : ¬ ∃ a, accident a := by
  rintro ⟨a, h⟩
  by_cases hp : proper a
  · exact uncaused (fromPrinciples a h hp)
  · exact first (ordinary a h hp)

/-- I.3.6 arg. 2 and ad 2. The first members of different genera can
    depend on a common principle outside all those genera. The principle
    of the accident depends on the principle of the substance. -/
theorem distinct_categorial_principles_can_depend_on_one_extracategorial_source {T : Type}
    (g substance : T) (categoryFirst : T → Prop) (depends : T → T → Prop)
    (accidents : ∀ x, categoryFirst x → depends x substance) (substanceOrder : depends substance g)
    (transitive : ∀ x y z, depends x y → depends y z → depends x z) (outside : ¬ categoryFirst g) :
    (∀ x, categoryFirst x → depends x g) ∧ ¬ categoryFirst g :=
  ⟨fun x h => transitive x substance g (accidents x h) substanceOrder, outside⟩

end Aquinas.GenusAndAccident
