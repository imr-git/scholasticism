import Scholasticism.Aquinas.TimeAtTheBeginningAndTheMeasuresOfChange

namespace Aquinas.Prima

/-- ST I. 67.1, arg. 1 Christ as light and as stone. -/
theorem augustines_different_judgments_about_light_and_stone_exclude_a_uniform_rule_for_every_sensible_name_of_christ
    (Kind : Type)
    (light stone : Kind)
    (bodilyName properInChrist : Kind → Prop)
    (both : bodilyName light ∧ bodilyName stone)
    (contrast : properInChrist light ∧ ¬ properInChrist stone)
    : (¬ (∀ n, bodilyName n → ¬ properInChrist n) ∧ ¬ (∀ n, bodilyName n → properInChrist n)) ∧ light ≠ stone := by
  exact ⟨⟨fun all => all _ both.1 contrast.1,fun all => contrast.2 (all _ both.2)⟩,fun e => contrast.2 (e ▸ contrast.1)⟩

/-- ST I. 67.1, arg. 2 Intelligible light. -/
theorem dionysiuss_account_of_light_reaching_an_intellect_applies_to_the_removal_of_ignorance_without_a_visible_ray
    (Person : Type)
    (mind : Person)
    (freedFromIgnorance understands intellectualLight seesRay : Person → Prop)
    (gift : freedFromIgnorance mind)
    (disclosure : ∀ p, freedFromIgnorance p → understands p)
    (naming : ∀ p, understands p → intellectualLight p)
    (spiritual : ¬ seesRay mind)
    : (intellectualLight mind ∧ ¬ seesRay mind) ∧ ¬ (∀ p, intellectualLight p → seesRay p) := by
  have h := naming _ (disclosure _ gift)
  exact ⟨⟨h,spiritual⟩,fun all => spiritual (all _ h)⟩

/-- ST I. 67.1, arg. 3 The scope of the Pauline predicate. -/
theorem pauls_connection_of_light_with_disclosure_extends_to_intellectual_manifestation_given_the_objectors_reading_of_its_scope
    (Kind : Type)
    (thought : Kind)
    (madeKnown spiritual visible namedLight : Kind → Prop)
    (inward : spiritual thought ∧ madeKnown thought)
    (paul : ∀ x, madeKnown x → namedLight x)
    (immaterial : ∀ x, spiritual x → ¬ visible x)
    : (namedLight thought ∧ ¬ visible thought) ∧ ¬ (∀ x, namedLight x → visible x) := by
  have h := paul _ inward.2
  have n := immaterial _ inward.1
  exact ⟨⟨h,n⟩,fun all => n (all _ h)⟩

/-- ST I. 67.1, s. c. Ambrose’s use of radiance. -/
theorem the_bodily_origin_of_radiance_as_a_likeness_can_coexist_with_its_role_in_ambroses_confession_of_the_son
    (Kind : Type)
    (radiance wisdom : Kind)
    (likeness unity confesses transferred : Kind → Prop)
    (classes : likeness radiance ∧ unity wisdom)
    (likenessCase : ∀ n, likeness n → confesses n)
    (unityCase : ∀ n, unity n → confesses n)
    (transfer : transferred radiance)
    : (confesses radiance ∧ confesses wisdom) ∧ transferred radiance ∧ ¬ (∀ n, transferred n → ¬ confesses n) := by
  have h := the_likeness_and_unity_titles_in_ambroses_argument_both_bear_on_the_sons_divinity Kind radiance wisdom likeness unity confesses classes likenessCase unityCase
  exact ⟨h,transfer,fun all => all _ transfer h.1⟩

/-- ST I. 67.1, co. One name with two ranges. -/
theorem a_name_initially_confined_to_sight_can_apply_properly_to_a_nonvisual_manifestation_under_its_established_broader_use
    (Kind : Type)
    (mental ocular : Kind)
    (visible manifests broad narrow : Kind → Prop)
    (spiritual : manifests mental ∧ ¬ visible mental)
    (bodily : manifests ocular ∧ narrow ocular)
    (generalUse : ∀ x, broad x ↔ manifests x)
    (firstMeaning : ∀ x, narrow x → visible x)
    : (broad mental ∧ ¬ narrow mental) ∧ (broad ocular ∧ narrow ocular) ∧ ¬ (∀ x, broad x → narrow x) := by
  have h := literal_light_depends_on_the_scope_of_the_name Kind mental visible manifests broad narrow spiritual.1 spiritual.2 generalUse firstMeaning
  exact ⟨h,⟨(generalUse _).2 bodily.1,bodily.2⟩,fun all => h.2 (all _ h.1)⟩

/-- ST I. 67.1, co. The analogy of seeing. -/
theorem the_extension_of_seeing_to_tasting_and_to_knowledge_of_god_preserves_a_difference_between_sensory_and_intellectual_objects
    (Kind : Type)
    (flavor divineVision : Kind)
    (spokenOfAsSeeing otherSense intellectual bodily : Kind → Prop)
    (language : spokenOfAsSeeing flavor ∧ spokenOfAsSeeing divineVision)
    (taste : otherSense flavor)
    (beatitude : intellectual divineVision)
    (sensitive : ∀ x, otherSense x → bodily x)
    (direct : ∀ x, intellectual x → ¬ bodily x)
    : (spokenOfAsSeeing flavor ∧ bodily flavor) ∧ (spokenOfAsSeeing divineVision ∧ ¬ bodily divineVision) ∧ ¬ (∀ x, spokenOfAsSeeing x → bodily x) := by
  have n := direct _ beatitude
  exact ⟨⟨language.1,sensitive _ taste⟩,⟨language.2,n⟩,fun all => n (all _ language.2)⟩

end Aquinas.Prima
