import Scholasticism.Aquinas.TheFirstActualityAndTheConditionsOfALivingOperation

namespace Aquinas.Prima

/-- ST I. 76.7, arg. 1 The use of light and air in Augustine. -/
theorem augustines_light_and_air_as_instruments_would_be_intervening_bodies_in_substantial_union_only_if_government_and_union_were_identified
    (Kind : Type)
    (light air : Kind)
    (servesMotion body mediatesUnion : Kind → Prop)
    (instruments : servesMotion light ∧ servesMotion air)
    (material : body light ∧ body air)
    (transfer : ∀ x, servesMotion x → body x → mediatesUnion x)
    : (mediatesUnion light ∧ mediatesUnion air) ∧ (∃ x, body x ∧ mediatesUnion x) := by
  have l := transfer _ instruments.1 material.1
  exact ⟨⟨l,transfer _ instruments.2 material.2⟩,⟨light,material.1,l⟩⟩

/-- ST I. 76.7, arg. 2 Breath as a condition of animal life. -/
theorem the_failure_of_union_after_loss_of_bodily_spirit_identifies_an_intermediary_only_if_every_necessary_condition_is_such_an_intermediary
    (Kind : Type)
    (spirit : Kind)
    (necessary material link : Kind → Prop)
    (withdrawal : necessary spirit)
    (corporeal : material spirit)
    (rule : ∀ x, necessary x → link x)
    : link spirit ∧ (∃ x, material x ∧ link x) := by
  have h := rule _ withdrawal
  exact ⟨h,⟨spirit,corporeal,h⟩⟩

/-- ST I. 76.7, arg. 3 The proposed celestial light. -/
theorem a_celestial_light_follows_as_intermediary_only_if_difference_of_natures_demands_a_body_and_only_that_light_qualifies
    (Kind : Type)
    (light : Kind)
    (unlike : Prop)
    (bridge incorruptibleBody : Kind → Prop)
    (distance : unlike)
    (need : unlike → (∃ x, bridge x ∧ incorruptibleBody x))
    (exclusive : ∀ x, bridge x → incorruptibleBody x → x = light)
    : bridge light ∧ incorruptibleBody light := by
  obtain ⟨x,h,k⟩ := need distance
  rw [← exclusive _ h k]
  exact ⟨h,k⟩

/-- ST I. 76.7, s. c. Aristotle’s wax and its shape. -/
theorem the_wax_and_its_shape_give_an_example_of_unity_without_a_third_body_in_between
    (Kind : Type)
    (wax shape : Kind)
    (united : Kind → Kind → Prop)
    (thirdBody : Kind → Kind → Kind → Prop)
    (caseWax : united wax shape)
    (direct : ¬ (∃ z, thirdBody z wax shape))
    : (united wax shape ∧ ¬ (∃ z, thirdBody z wax shape)) ∧ ¬ (∀ x y, united x y → (∃ z, thirdBody z x y)) := by
  exact ⟨⟨caseWax,direct⟩,fun all => direct (all _ _ caseWax)⟩

/-- ST I. 76.7, co. Unity and actuality. -/
theorem the_agent_which_actualizes_matter_need_not_itself_be_a_third_constituent_between_that_matter_and_its_form
    (Kind : Type)
    (soul body agent : Kind)
    (informs mediated : Kind → Kind → Prop)
    (intermediate : Kind → Kind → Kind → Prop)
    (produces : Kind → Kind → Prop)
    (formal : informs soul body)
    (proposed : ∀ x y, mediated x y → (∃ z, intermediate z x y))
    (immediate : ∀ x y z, informs x y → ¬ intermediate z x y)
    (cause : produces agent body)
    : (produces agent body ∧ ¬ intermediate agent soul body) ∧ ¬ mediated soul body := by
  have n := formal_union_requires_no_intermediate_body Kind soul body informs mediated intermediate formal proposed immediate
  exact ⟨⟨cause,immediate _ _ _ formal⟩,n⟩

/-- ST I. 76.7, co. The first body in the Platonist account. -/
theorem a_perpetual_first_vehicle_could_survive_the_death_of_an_earthly_body_and_would_therefore_be_an_additional_body
    (Kind : Type)
    (vehicle earthly : Kind)
    (remains firstUsed : Kind → Prop)
    (perpetual : firstUsed vehicle ∧ remains vehicle)
    (mortal : ¬ remains earthly)
    : (vehicle ≠ earthly ∧ firstUsed vehicle) ∧ (∃ x, firstUsed x ∧ x ≠ earthly) := by
  have d : vehicle ≠ earthly := fun e => mortal (e ▸ perpetual.2)
  exact ⟨⟨d,perpetual.1⟩,⟨vehicle,perpetual.1,d⟩⟩

/-- ST I. 76.7, co. Three heavens and three grades of soul. -/
theorem the_proposed_starry_crystalline_and_empyrean_lights_cannot_be_bodily_connectors_if_illumination_is_no_body
    (Person Kind : Type)
    (air light : Person)
    (region : Kind)
    (occupies : Person → Kind → Prop)
    (body connector : Person → Prop)
    (airBody : body air)
    (distinct : light ≠ air)
    (together : occupies light region ∧ occupies air region)
    (place : ∀ a b r, body a → body b → occupies a r → occupies b r → a = b)
    (medium : ∀ x, connector x → body x)
    : (¬ body light ∧ ¬ connector light) ∧ ¬ (∀ x, occupies x region → connector x) := by
  have h := illuminated_air_and_its_light_cannot_both_be_distinct_bodies_if_each_place_admits_only_one_natural_body Person Kind air light region occupies body airBody distinct together place
  have n := fun c => h.2 (medium _ c)
  exact ⟨⟨h.2,n⟩,fun all => n (all _ together.1)⟩

/-- ST I. 76.7, ad 1 What administration means. -/
theorem augustines_account_of_the_government_of_flesh_and_aristotles_breath_can_support_instrumental_motion_without_a_bodily_origin_of_the_soul
    (Kind : Type)
    (air light : Kind)
    (usedInMotion sourceOfSoul : Kind → Prop)
    (instruments : usedInMotion air ∧ usedInMotion light)
    (exclusions : ¬ sourceOfSoul air ∧ ¬ sourceOfSoul light)
    : (usedInMotion air ∧ ¬ sourceOfSoul air) ∧ (usedInMotion light ∧ ¬ sourceOfSoul light) ∧ ¬ (∀ x, usedInMotion x → sourceOfSoul x) := by
  exact ⟨⟨instruments.1,exclusions.1⟩,⟨instruments.2,exclusions.2⟩,fun all => exclusions.1 (all _ instruments.1)⟩

/-- ST I. 76.7, ad 2 A condition for life and an instrument for motion. -/
theorem the_loss_of_a_required_disposition_can_end_a_union_which_it_does_not_constitute
    (Kind : Type)
    (failure : Kind)
    (spiritPresent disposed united : Kind → Prop)
    (bodilyLink : Prop)
    (loss : ¬ spiritPresent failure)
    (preparation : ∀ t, disposed t → spiritPresent t)
    (fitness : ∀ t, united t → disposed t)
    (direct : ¬ bodilyLink)
    : (¬ disposed failure ∧ ¬ united failure) ∧ ¬ bodilyLink := by
  have n := fun h => loss (preparation _ h)
  exact ⟨⟨n,fun u => n (fitness _ u)⟩,direct⟩

/-- ST I. 76.7, ad 3 Difference considered in abstraction. -/
theorem the_contrast_of_actuality_and_potency_does_not_make_them_two_separately_existing_things_with_an_intermediate_body
    (Person Kind : Type)
    (soul body : Person)
    (actOfBeing : Person → Kind)
    (actsAsForm : Person → Prop)
    (unity : actOfBeing soul = actOfBeing body)
    (contrast : actsAsForm soul ∧ ¬ actsAsForm body)
    : (soul ≠ body ∧ actOfBeing soul = actOfBeing body) ∧ ¬ (∀ x y, x ≠ y → actOfBeing x ≠ actOfBeing y) := by
  have d : soul ≠ body := fun e => contrast.2 (e ▸ contrast.1)
  exact ⟨⟨d,unity⟩,fun all => all _ _ d unity⟩

end Aquinas.Prima
