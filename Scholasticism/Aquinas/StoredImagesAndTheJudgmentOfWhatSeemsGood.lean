import Scholasticism.Aquinas.SpiritualMinistry
import Scholasticism.Aquinas.SuggestingAnObjectAndOriginatingConsent

namespace Aquinas.StoredImagesAndTheJudgmentOfWhatSeemsGood

/-- I-II.80.2, arg. 1. Even vegetative activity has an inward principle. The objection interprets this as excluding all help from outside in any vital motion. -/
theorem the_intrinsic_principle_of_life_excludes_exterior_cooperation_only_if_the_intrinsic_principle_is_the_only_possible_contributor
    {A C : Type}
    (episode : A)
    (outside : C)
    (living : A → Prop)
    (internal contributes : C → A → Prop)
    (life : living episode)
    (outsideScope : ¬ internal outside episode)
    (exclusivity : ∀ a c, living a → contributes c a → internal c a) :
    ¬ contributes outside episode := fun h => outsideScope (exclusivity _ _ life h)

/-- I-II.80.2, ad 1. Aquinas’s reply uses exterior heat assisting digestion as a counterexample to the exclusive reading of intrinsic vital agency. -/
theorem an_intrinsic_power_of_digestion_can_exercise_its_own_activity_while_exterior_heat_helps_that_activity
    {C A : Type}
    (heat power : C)
    (digestion : A)
    (activates : C → C → Prop)
    (completes helps : C → A → Prop)
    (warmth : activates heat power)
    (living : completes power digestion)
    (assistance : ∀ x y a, activates x y → completes y a → helps x a)
    (different : heat ≠ power) :
    (completes power digestion ∧ helps heat digestion) ∧ ¬ (∀ c, helps c digestion → c = power) := by
  have r := Aquinas.InternalPowersExternalInducementsAndConsent.an_external_inducement_can_act_through_an_internal_principle_without_replacing_that_principle heat power digestion activates completes helps warmth living assistance different
  exact ⟨⟨r.1.2,r.1.1⟩,fun all => different (all _ r.1.1)⟩

/-- I-II.80.2, arg. 2. The objection appeals to the exclusive divine power beyond the natural order and treats every image without a present object as exceeding that order. -/
theorem the_normal_sensory_origin_of_an_image_would_exclude_reactivation_without_present_sensation_if_every_such_reactivation_were_supernatural
    {E : Type}
    (dream : E)
    (seenNow recalledOutsideNature withinCreatedPower : E → Prop)
    (absent : ¬ seenNow dream)
    (exception : ∀ e, ¬ seenNow e → recalledOutsideNature e)
    (limit : ∀ e, recalledOutsideNature e → ¬ withinCreatedPower e) :
    ¬ withinCreatedPower dream := limit _ (exception _ absent)

/-- I-II.80.2, ad 2. The earlier account of local motion allows a change in position without the production of a new intrinsic form. The reply applies this to the reappearance of a stored image. -/
theorem local_motion_of_an_existing_medium_can_be_admissible_to_a_created_spirit_on_aquinas_account_without_conferment_of_a_new_substantial_form
    {E : Type}
    (change : E)
    (changesPlace needsForm admissible recalled : E → Prop)
    (localChange : changesPlace change)
    (exterior : ∀ e, changesPlace e → ¬ needsForm e)
    (scope : ∀ e, changesPlace e → ¬ needsForm e → admissible e)
    (effect : recalled change) :
    (recalled change ∧ admissible change ∧ ¬ needsForm change) ∧ ¬ (∀ e, recalled e → needsForm e) := by
  have a := Aquinas.Prima.local_motion_changes_an_extrinsic_term_without_a_new_substantial_form E change changesPlace needsForm admissible localChange exterior scope
  have n := exterior _ localChange
  exact ⟨⟨effect,a,n⟩,fun all => n (all _ effect)⟩

/-- I-II.80.2, arg. 3. The objection denies that the adversary can impress either faculty. It compares the supposed production of imagined forms with the production of substantial forms. -/
theorem denying_access_to_intellect_and_imagination_would_exclude_interior_inducement_if_the_two_exhausted_its_routes
    {A : Type}
    (caseAct : A)
    (inner intellect imagination : A → Prop)
    (routes : ∀ a, inner a → intellect a ∨ imagination a)
    (limits : ¬ intellect caseAct ∧ ¬ imagination caseAct) :
    ¬ inner caseAct := fun h => (routes _ h).elim limits.1 limits.2

/-- I-II.80.2, ad 3. This reply gives a reason of its own. A form received originally from sense can later be represented from the stored impression. -/
theorem the_sensory_origin_of_a_form_is_consistent_with_its_later_reappearance_without_the_same_external_object_present
    {T : Type}
    (perception dream : T)
    (presented represented stored : T → Prop)
    (origin : presented perception)
    (later : stored dream ∧ ¬ presented dream)
    (recovery : ∀ t, stored t → represented t) :
    (presented perception ∧ represented dream ∧ ¬ presented dream) ∧ ¬ (∀ t, represented t → presented t) := by
  have d := recovery _ later.1
  exact ⟨⟨origin,d,later.2⟩,fun all => later.2 (all _ d)⟩

/-- I-II.80.2, s. c.. The counterargument asserts a case without a visible appearance. It requires an added division of cases to establish the possibility of some inward influence. -/
theorem the_possibility_of_temptation_without_a_visible_apparition_refutes_the_claim_that_every_temptation_occurs_only_through_such_an_apparition
    {A : Type}
    (hidden : A)
    (tempted visible inward : A → Prop)
    (caseAtHand : tempted hidden ∧ ¬ visible hidden)
    (division : ∀ a, tempted a → visible a ∨ inward a) :
    (∃ a, tempted a ∧ inward a) ∧ ¬ (∀ a, tempted a → visible a) := ⟨⟨hidden,caseAtHand.1,(division _ caseAtHand.1).resolve_left caseAtHand.2⟩,fun all => caseAtHand.2 (all _ caseAtHand.1)⟩

/-- I-II.80.2, co.. Aquinas uses the Prima’s account of imagination and a passage on sleep to connect a retained image with a passion-influenced judgment. The argument depends on the historical psychological premises stated here. -/
theorem reactivation_of_an_impression_and_its_coloring_by_a_passion_give_an_indirect_route_to_what_appears_good
    {C F : Type}
    (spirit : C)
    (image : F)
    (canMove canActivate : C → F → Prop)
    (embodied charged seemsGood : F → Prop)
    (bodily : embodied image)
    (motion : canMove spirit image)
    (medium : ∀ c f, embodied f → canMove c f → canActivate c f)
    (passion : charged image)
    (salience : ∀ c f, canActivate c f → charged f → seemsGood f) :
    canActivate spirit image ∧ seemsGood image := by
  have a := Aquinas.Prima.the_angelic_account_of_imagination_works_through_bodily_movement C F spirit image canMove canActivate embodied bodily motion medium
  exact ⟨a,salience _ _ a passion⟩

end Aquinas.StoredImagesAndTheJudgmentOfWhatSeemsGood
