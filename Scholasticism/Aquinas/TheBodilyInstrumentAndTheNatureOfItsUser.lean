import Scholasticism.Lombard.BodiesAndOrdersArguments
import Scholasticism.Aquinas.NaturalIncorruptibilityAndTheContinuedGiftOfBeing

namespace Aquinas.Prima

/-- ST I. 51.1, arg. 1 What would survive the end of the present world. -/
theorem origen_on_the_end_of_the_world_requires_bodily_subsistence_if_the_rational_creatures_survive_and_only_god_can_be_entirely_bodiless
    (Person Kind : Type)
    (angel : Person)
    (endStage : Kind)
    (lives hasBody : Person → Kind → Prop)
    (rationalCreature naturallyEmbodied : Person → Prop)
    (survives : lives angel endStage)
    (created : rationalCreature angel)
    (trinitarianPrivilege : ∀ x t, rationalCreature x → lives x t → hasBody x t)
    (naturalUnion : ∀ x, rationalCreature x → (∀ t, lives x t → hasBody x t) → naturallyEmbodied x)
    : (∃ x, hasBody x endStage) ∧ naturallyEmbodied angel := by
  exact ⟨⟨angel,trinitarianPrivilege _ _ created survives⟩,naturalUnion _ created (fun t h => trinitarianPrivilege _ t created h)⟩

/-- ST I. 51.1, arg. 1 Bernard’s two purposes of a bodily instrument. -/
theorem a_body_needed_to_assist_another_and_a_body_needed_to_acquire_ones_own_knowledge_have_different_extensions_in_bernards_sermon
    (Kind : Type)
    (human angel god : Kind)
    (needsForLearning needsForService : Kind → Prop)
    (humanUses : needsForLearning human ∧ needsForService human)
    (office : needsForService angel)
    (intellect : ¬ needsForLearning angel)
    (freedom : ¬ needsForService god)
    : (human ≠ angel ∧ angel ≠ god) ∧ ¬ (∀ x, needsForService x → needsForLearning x) := by
  exact ⟨⟨fun e => intellect (e ▸ humanUses.1),fun e => freedom (e ▸ office)⟩,fun all => intellect (all _ office)⟩

/-- ST I. 51.1, arg. 1 The link from demons to good angels. -/
theorem transfer_from_a_demons_aerial_body_to_a_good_angel_requires_treating_the_body_as_a_feature_of_their_shared_nature
    (Person Kind : Type)
    (demon angel : Person)
    (nature : Person → Kind)
    (aerial embodied : Person → Prop)
    (shared : nature demon = nature angel)
    (attributed : aerial demon)
    (consequence : ∀ x, aerial x → embodied x)
    (essential : ∀ x y, nature x = nature y → embodied x → embodied y)
    : embodied demon ∧ embodied angel := by
  have h := consequence _ attributed
  exact ⟨h,essential _ _ shared h⟩

/-- ST I. 51.1, arg. 2 From a homiletic name to a definition. -/
theorem calling_the_messenger_a_rational_animal_yields_bodily_composition_if_the_term_has_its_literal_generic_sense
    (Kind : Type)
    (herald : Kind)
    (calledAnimal animal embodied ensouled : Kind → Prop)
    (homily : calledAnimal herald)
    (literal : ∀ x, calledAnimal x → animal x)
    (genusRule : ∀ x, animal x → embodied x ∧ ensouled x)
    : animal herald ∧ (embodied herald ∧ ensouled herald) := by
  have h := literal _ homily
  exact ⟨h,genusRule _ h⟩

/-- ST I. 51.1, arg. 3 The proposed ascent from soul to angel. -/
theorem ascending_from_the_souls_life_to_the_angels_requires_counting_formal_vivification_as_a_perfection_transferable_to_the_higher_life
    (Kind : Type)
    (soul angel : Kind)
    (higherThan : Kind → Kind → Prop)
    (givesFormalLife lives : Kind → Prop)
    (soulCase : lives soul ∧ givesFormalLife soul)
    (rank : higherThan angel soul)
    (transfer : ∀ x y, higherThan x y → lives y → givesFormalLife y → givesFormalLife x)
    : givesFormalLife soul ∧ givesFormalLife angel := by
  exact ⟨soulCase.2,transfer _ _ rank soulCase.1 soulCase.2⟩

/-- ST I. 51.1, s. c. The whole and the power by which it understands. -/
theorem dionysiuss_predication_of_incorporeality_supports_the_denial_of_a_natural_body_when_it_applies_to_the_whole_angel
    (Kind : Type)
    (angel : Kind)
    (intellectual incorporealWhole naturalBody : Kind → Prop)
    (order : intellectual angel)
    (testimony : ∀ x, intellectual x → incorporealWhole x)
    (composition : ∀ x, naturalBody x → ¬ incorporealWhole x)
    : incorporealWhole angel ∧ ¬ naturalBody angel := by
  have h := testimony _ order
  exact ⟨h,fun c => composition _ c h⟩

/-- ST I. 51.1, co. From the wing example to an existence claim. -/
theorem a_wingless_animal_refutes_the_universality_of_wings_while_the_analogy_alone_does_not_instantiate_a_bodiless_intellect
    (Kind : Type)
    (runner : Kind)
    (animal winged intellect embodied : Kind → Prop)
    (caseAnimal : animal runner ∧ ¬ winged runner)
    (interpretation : ∀ x, intellect x → embodied x)
    : ¬ (∀ x, animal x → winged x) ∧ ¬ (∃ x, intellect x ∧ ¬ embodied x) := by
  exact ⟨fun all => caseAnimal.2 (all _ caseAnimal.1),fun ⟨x,k,no⟩ => no (interpretation _ k)⟩

/-- ST I. 51.1, co. The premise that supplies the perfect intellect. -/
theorem the_imperfect_intellects_reliance_on_sense_and_the_priority_of_a_perfect_intellect_yield_two_distinct_subjects
    (Kind : Type)
    (human : Kind)
    (imperfect perfect embodied learnsBySense : Kind → Prop)
    (beginning : imperfect human ∧ learnsBySense human)
    (priority : ∀ x, imperfect x → (∃ y, perfect y))
    (function : ∀ x, embodied x → learnsBySense x)
    (perfection : ∀ x, perfect x → ¬ learnsBySense x)
    : ∃ y, perfect y ∧ ¬ embodied y ∧ y ≠ human := by
  obtain ⟨y,p,no⟩ := perfect_intellectual_substance_requires_no_natural_organ Kind perfect embodied learnsBySense function perfection (priority _ beginning.1)
  exact ⟨y,p,no,fun e => perfection _ p (e ▸ beginning.2)⟩

/-- ST I. 51.1, ad 1 Varro in Augustine and the appeal to the psalm. -/
theorem a_creator_exalted_above_every_created_whole_cannot_be_the_worlds_constituent_soul
    (Person Kind : Type)
    (god : Person)
    (world : Kind)
    (higher constituent worldSoul : Person → Kind → Prop)
    (psalm : higher god world)
    (formalRole : ∀ x w, worldSoul x w → constituent x w)
    (transcendence : ∀ x w, higher x w → ¬ constituent x w)
    : ¬ constituent god world ∧ ¬ worldSoul god world := by
  have no := transcendence _ _ psalm
  exact ⟨no,fun h => no (formalRole _ _ h)⟩

/-- ST I. 51.1, ad 1 A question Bernard expressly leaves open. -/
theorem bernards_two_open_accounts_of_ministry_agree_on_the_use_of_a_body_and_disagree_on_a_body_of_the_angels_own
    (Kind : Type)
    (own assumed : Kind)
    (ministers hasNaturalBody : Kind → Prop)
    (firstReading : ministers own ∧ hasNaturalBody own)
    (secondReading : ministers assumed ∧ ¬ hasNaturalBody assumed)
    : (own ≠ assumed ∧ (∃ x, ministers x ∧ hasNaturalBody x)) ∧ ¬ (∀ x, ministers x → hasNaturalBody x) := by
  exact ⟨⟨fun e => secondReading.2 (e ▸ firstReading.2),⟨own,firstReading⟩⟩,fun all => secondReading.2 (all _ secondReading.1)⟩

/-- ST I. 51.1, ad 1 Temporary bodily service. -/
theorem a_messenger_may_use_a_visible_instrument_on_a_mission_and_dispense_with_that_instrument_afterward
    (Person Kind : Type)
    (messenger : Person)
    (mission afterwards : Kind)
    (uses : Person → Kind → Prop)
    (service : uses messenger mission)
    (dismissal : ¬ uses messenger afterwards)
    : mission ≠ afterwards ∧ ¬ (∀ x t, uses x t → (∀ u, uses x u)) := by
  exact ⟨fun e => dismissal (e ▸ service),Lombard.using_a_bodily_sign_does_not_establish_a_permanent_body_of_the_messenger messenger mission afterwards uses service dismissal⟩

/-- ST I. 51.1, ad 1 The two conditions in Augustine’s Genesis commentary. -/
theorem the_two_readings_of_augustines_conditional_both_leave_genesis_intact_but_only_one_affirms_an_aerial_body
    (Kind : Type)
    (grant suspend : Kind)
    (aerial birds consistent : Kind → Prop)
    (yes : aerial grant)
    (no : ¬ aerial suspend)
    (genesis : ∀ w, birds w)
    (reconciliation : ∀ w, birds w → aerial w → consistent w)
    : (birds grant ∧ birds suspend ∧ grant ≠ suspend) ∧ ¬ (∀ w, birds w → (aerial w → consistent w) → aerial w) := by
  have h := Lombard.augustines_conditional_accommodation_of_aerial_creatures_to_genesis_does_not_assert_the_hypothesis grant suspend aerial birds consistent yes no genesis reconciliation
  exact ⟨⟨h.1.2.1,h.2.1.1,fun e => no (e ▸ yes)⟩,h.2.2⟩

/-- ST I. 51.1, ad 2 The Epiphany homily on two kinds of signs. -/
theorem gregorys_contrast_between_a_speaking_herald_and_a_visible_star_classifies_how_the_message_is_given
    (Kind : Type)
    (herald star : Kind)
    (announces speaks givesVisibleSign : Kind → Prop)
    (shepherds : announces herald ∧ speaks herald)
    (magi : announces star ∧ givesVisibleSign star)
    (silence : ¬ speaks star)
    : (herald ≠ star ∧ (∃ x, announces x ∧ givesVisibleSign x ∧ ¬ speaks x)) ∧ ¬ (∀ x, announces x → speaks x) := by
  exact ⟨⟨fun e => silence (e ▸ shepherds.2),⟨star,magi.1,magi.2,silence⟩⟩,fun all => silence (all _ magi.1)⟩

/-- ST I. 51.1, ad 3 Two ways of giving life. -/
theorem giving_life_as_an_efficient_cause_and_as_a_constituent_form_have_different_conditions_of_predication
    (Kind : Type)
    (god soul angel : Kind)
    (efficient formalLife part complete : Kind → Prop)
    (hannah : efficient god)
    (divineComplete : complete god)
    (soulCase : formalLife soul)
    (angelic : complete angel)
    (constituent : ∀ x, formalLife x → part x)
    (entirety : ∀ x, complete x → ¬ part x)
    : (part soul ∧ ¬ formalLife angel) ∧ ¬ (∀ x, efficient x → formalLife x) := by
  exact ⟨⟨constituent _ soulCase,fun h => entirety _ angelic (constituent _ h)⟩,fun all => entirety _ divineComplete (constituent _ (all _ hannah))⟩

end Aquinas.Prima
