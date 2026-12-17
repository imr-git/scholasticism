import Scholasticism.Aquinas.IntegralHumanity

namespace Aquinas.BodySoulAndTheTwoKindsOfUnion

/-- III.5.1, arg. 2. Leo preserves the dignity of the higher nature in the assumption. The objection adds that even a personal union with a body would compromise that dignity. -/
theorem the_objection_from_dignity_requires_every_union_with_a_body_to_diminish_divinity
    (union lowersDignity diminishes : Prop)
    (leo : ¬ diminishes)
    (dignity : lowersDignity → diminishes)
    (extension : union → lowersDignity) :
    ¬ union := fun u => leo (dignity (extension u))

/-- III.5.1, ad 2. Aquinas uses the personal union already distinguished in III.2. Becoming the form of the body would involve a natural composition. The assumed humanity belongs to the person without entering the divine nature. -/
theorem the_assumed_humanity_belongs_to_the_word_without_making_the_word_a_bodily_form
    {N P : Type}
    (humanity : N)
    (word : P)
    (assumed belongs intrinsic bodilyForm : N → P → Prop)
    (incarnation : assumed humanity word)
    (personal : ∀ n p, assumed n p → belongs n p)
    (natures : ¬ intrinsic humanity word)
    (composition : ∀ n p, bodilyForm n p → intrinsic n p) :
    (belongs humanity word ∧ ¬ intrinsic humanity word) ∧ ¬ bodilyForm humanity word := by
  have h := Aquinas.PersonalUnion.humanity_belongs_to_the_person humanity word assumed belongs intrinsic incarnation personal natures
  exact ⟨h,fun f => h.2 (composition _ _ f)⟩

/-- III.5.2, arg. 3. The objection treats the rank of a body as a material as the decisive criterion for its choice. Given the unique highest rank assigned to heavenly matter, that criterion rules out earthly clay. -/
theorem maximizing_the_dignity_of_the_material_would_favor_celestial_matter_on_the_objections_premises
    {M : Type}
    (chosen heavenly clay : M)
    (highest : M → Prop)
    (best : highest chosen)
    (hierarchy : ∀ m, highest m → m = heavenly)
    (distinction : heavenly ≠ clay) :
    chosen = heavenly ∧ chosen ≠ clay := ⟨hierarchy _ best,fun h => distinction ((hierarchy _ best).symm.trans h)⟩

/-- III.5.2, ad 3. In the artistic example Theophilus adduces, the work in ordinary clay wins praise for its maker. Elevating the material can therefore reveal skill even when its starting rank is low. -/
theorem the_work_in_common_clay_is_a_counterexample_to_restricting_skill_to_precious_material
    {M : Type}
    (clay : M)
    (precious elevated manifestsSkill : M → Prop)
    (ordinary : ¬ precious clay)
    (raised : elevated clay)
    (work : ∀ m, elevated m → manifestsSkill m) :
    (manifestsSkill clay ∧ ¬ precious clay) ∧ ¬ (∀ m, manifestsSkill m → precious m) := ⟨⟨work _ raised,ordinary⟩,fun all => ordinary (all _ (work _ raised))⟩

/-- III.5.3, arg. 3. Joining a human soul to a body constitutes a human nature. The objection reads the denial of a common species as applying to the product of that very union. -/
theorem the_damascene_objection_excludes_a_soul_only_by_applying_the_species_denial_to_the_human_composite
    (soulAssumed animated compositeSpecies commonSpecies : Prop)
    (animation : soulAssumed → animated)
    (humanForm : animated → compositeSpecies)
    (reading : compositeSpecies → commonSpecies)
    (denial : ¬ commonSpecies) :
    ¬ soulAssumed := fun s => denial (reading (humanForm (animation s)))

/-- III.5.3, s. c.. Augustine distinguishes what John names because it can appear to human eyes from the human whole assumed. The presence of the soul supplies a counterexample to exhaustiveness of the visible list. -/
theorem naming_the_visible_flesh_in_john_does_not_exclude_an_invisible_constituent_of_the_humanity
    {K : Type}
    (flesh soul : K)
    (received appears named : K → Prop)
    (assumed : received flesh ∧ received soul)
    (visibility : appears flesh ∧ ¬ appears soul)
    (naming : ∀ k, named k ↔ appears k) :
    (named flesh ∧ ¬ named soul) ∧ ¬ (∀ k, received k → named k) := ⟨⟨(naming _).2 visibility.1,fun h => visibility.2 ((naming _).1 h)⟩,fun all => visibility.2 ((naming _).1 (all _ assumed.2))⟩

/-- III.5.3, ad 3. The reply asserts human composition while ruling out a third species arising from divinity and humanity. The earlier argument from identity of nature with the mother tests that second proposal. -/
theorem the_human_species_constituted_by_soul_and_body_differs_from_a_third_species_attributed_to_mixture
    {N : Type}
    (assumed father mother : N)
    (madeFromSoulAndBody : N → Prop)
    (thirdSpecies : Prop)
    (human : madeFromSoulAndBody assumed)
    (kinship : assumed = mother)
    (newKind : thirdSpecies → assumed ≠ father ∧ assumed ≠ mother) :
    madeFromSoulAndBody assumed ∧ ¬ thirdSpecies := ⟨human,Aquinas.PersonalUnion.mixture_loses_consubstantiality assumed father mother thirdSpecies newKind (Or.inr kinship)⟩

/-- III.5.4, arg. 3. The objection joins the name Incarnation to Aristotle’s exclusion of an organ for intellection. Restricting the scope of assumption to flesh and operations of bodily organs supplies the contested step. -/
theorem restricting_incarnation_to_flesh_and_the_acts_of_its_organs_would_exclude_the_intellect
    {K : Type}
    (intellect : K)
    (flesh organAct assumed : K → Prop)
    (immaterial : ¬ flesh intellect ∧ ¬ organAct intellect)
    (restriction : ∀ k, assumed k → flesh k ∨ organAct k) :
    ¬ assumed intellect := fun a => (restriction _ a).elim immaterial.1 immaterial.2

/-- III.5.4, s. c.. The touchable flesh in Luke and laying down of life in John supply two distinct claims. Isaiah’s servant, read of the same person, supplies the understanding attributed to him. A claim about bodily reality alone would leave this last step open. -/
theorem fulgentius_assigns_distinct_testimonies_to_the_flesh_the_soul_and_the_intellect_of_one_speaker
    {P : Type}
    (christ : P)
    (touchable laysDownLife understands hasFlesh hasSoul hasIntellect : P → Prop)
    (luke : touchable christ)
    (john : laysDownLife christ)
    (isaiah : understands christ)
    (body : ∀ p, touchable p → hasFlesh p)
    (life : ∀ p, laysDownLife p → hasSoul p)
    (mind : ∀ p, understands p → hasIntellect p) :
    hasFlesh christ ∧ hasSoul christ ∧ hasIntellect christ := ⟨body _ luke,life _ john,mind _ isaiah⟩

end Aquinas.BodySoulAndTheTwoKindsOfUnion
