import Scholasticism.Aquinas.TheFruitOfTheVineAndTheSignOfTheJoinedPeople

namespace Aquinas.TheDifferenceBetweenConsecrationParticipationAndItsSign

/-- III.74.7, arg. 1. Cyprian compares the cup with bread made from flour and water. To infer that both mixtures constitute their materials the objection requires the analogy to hold for essence. -/
theorem the_cyprianic_analogy_moves_from_bread_to_wine_only_if_each_mixture_has_the_same_constitutive_status
    {M : Type}
    (bread wine : M)
    (constitutive : M → Prop)
    (breadCase : constitutive bread)
    (parity : constitutive bread → constitutive wine) :
    constitutive wine := parity breadCase

/-- III.74.7, ad 1. Aquinas interprets Cyprian’s impossibility as failure of fitting observance. Lombard IV.11 c.5 states the relevant distinction. Water constitutes bread in Aquinas’s account but water added to wine plays a different role. -/
theorem an_obligatory_mixture_can_be_omitted_in_a_valid_case_although_it_remains_obligatory
    {C : Type}
    (omission : C)
    (valid mixed required : C → Prop)
    (reportGiven : valid omission)
    (absent : ¬ mixed omission)
    (norm : required omission) :
    required omission ∧ ¬ (∀ c, valid c → mixed c) := Lombard.the_duty_to_mix_water_with_wine_is_distinct_from_nullity_after_an_ignorant_omission omission valid mixed required reportGiven absent norm

/-- III.74.7, arg. 2. The objection proceeds from the water and blood in John 19 to the equal necessity of their ritual signs. The argument presupposes a rule about all co-witnessed features. -/
theorem two_things_witnessed_in_the_passion_have_equal_necessity_only_if_their_ritual_signs_inherit_the_same_status
    {M : Type}
    (blood water : M)
    (witnessed necessary : M → Prop)
    (testimony : witnessed blood ∧ witnessed water)
    (first : necessary blood)
    (parity : ∀ x y, witnessed x → witnessed y → necessary x → necessary y) :
    necessary water := parity _ _ testimony.1 testimony.2 first

/-- III.74.7, ad 2. Aquinas distinguishes the shedding of blood in the Passion from the water as a sign of cleansing and refreshment. Their common narrative occurrence leaves their ritual roles distinct. -/
theorem the_memorial_may_distinguish_the_suffering_represented_and_the_cleansing_effect_signified_by_the_water
    {M : Type}
    (blood water : M)
    (cameFromSide signifiesCleansing requiredOnItsOwn : M → Prop)
    (testimony : cameFromSide blood ∧ cameFromSide water)
    (directSign : requiredOnItsOwn blood)
    (effectSign : signifiesCleansing water ∧ ¬ requiredOnItsOwn water) :
    cameFromSide water ∧ signifiesCleansing water ∧ ¬ (∀ m, cameFromSide m → requiredOnItsOwn m) ∧ blood ≠ water := ⟨testimony.2,effectSign.1,fun h => effectSign.2 (h _ testimony.2),fun h => effectSign.2 (h ▸ directSign)⟩

/-- III.74.7, arg. 3. The objection argues that indifference for necessity would make every kind of water equally admissible. Its inference projects a customary restriction onto validity. -/
theorem an_established_preference_for_real_water_would_imply_necessity_only_if_custom_tracked_validity_alone
    {W : Type}
    (rose : W)
    (customAllows couldBePresent : W → Prop)
    (usage : ¬ customAllows rose)
    (projection : ∀ w, couldBePresent w → customAllows w) :
    ¬ couldBePresent rose := fun h => usage (projection _ h)

/-- III.74.7, ad 3. Aquinas considers rosewater in two distinct settings. What already counts as wine does not need the kind of water added for its own identity. In the making of bread his account assigns true water a constitutive role. -/
theorem the_constraint_on_the_material_of_bread_differs_from_the_fittingness_of_the_water_added_to_the_chalice
    {R : Type}
    (cup loaf : R)
    (rosePresent canBeValid conforms : R → Prop)
    (chalice : rosePresent cup ∧ canBeValid cup ∧ ¬ conforms cup)
    (bread : rosePresent loaf)
    (composition : ∀ r, r = loaf → rosePresent r → ¬ canBeValid r) :
    (canBeValid cup ∧ ¬ conforms cup) ∧ ¬ canBeValid loaf ∧ ¬ (∀ r, rosePresent r → ¬ canBeValid r) := ⟨chalice.2,composition _ rfl bread,fun h => h _ chalice.1 chalice.2.1⟩

/-- III.74.7, s. c.. Aquinas supplies the application to failure to add water. The Master treats a reported wine-only omission while retaining the requirement of wine. Cyprian’s original admonition concerns the practice of water alone. -/
theorem the_scholastic_application_of_cyprians_pardon_to_omitted_water_does_not_allow_a_cup_without_wine
    {C : Type}
    (omission waterOnly : C)
    (valid mixed required hasWine : C → Prop)
    (accepted : valid omission)
    (absent : ¬ mixed omission)
    (norm : required omission)
    (wineCondition : ∀ c, valid c → hasWine c)
    (lacksWine : ¬ hasWine waterOnly) :
    (required omission ∧ ¬ (∀ c, valid c → mixed c)) ∧ ¬ valid waterOnly := Lombard.the_reported_exception_for_an_ignorant_omission_of_water_does_not_make_water_alone_sufficient omission waterOnly valid mixed required hasWine accepted absent norm wineCondition lacksWine

/-- III.74.7, co.. Water signifies subsequent ecclesial participation. III.74.2 established the difference between the complete consecrated sacrament and an individual recipient’s use. Aquinas applies this difference to the role of water. -/
theorem the_sign_of_subsequent_participation_has_a_different_scope_from_a_condition_of_completion_in_consecration
    {M : Type}
    (reserve : M)
    (consecrated used complete : M → Prop)
    (signOfUseNecessary : Prop)
    (blessing : consecrated reserve)
    (awaiting : ¬ used reserve)
    (completion : ∀ m, consecrated m → complete m)
    (signRule : signOfUseNecessary → ∀ m, complete m → used m) :
    (complete reserve ∧ ¬ used reserve) ∧ ¬ signOfUseNecessary := by
  have earlier := Aquinas.TheEndsOfTheEucharisticMatterAndTheQuestionOfQuantity.unapplied_eucharistic_matter_can_fall_under_a_consecration_although_unused_water_is_outside_the_baptismal_washing reserve consecrated used complete blessing awaiting completion
  exact ⟨earlier.1,fun h => earlier.2 (signRule h)⟩

/-- III.74.8, arg. 1. John’s witness sees water in the Passion. The objection interprets adequate ritual signification as requiring sensory discrimination in the completed mixture. -/
theorem the_visibility_of_water_in_john_would_require_visibility_in_the_final_mixture_only_under_a_temporal_sign_rule
    {C : Type}
    (cup : C)
    (dulySignifies visibleAfter ample : C → Prop)
    (requirement : dulySignifies cup)
    (temporalRule : ∀ c, dulySignifies c → visibleAfter c)
    (quantityRule : ∀ c, visibleAfter c → ample c) :
    ample cup := quantityRule _ (temporalRule _ requirement)

/-- III.74.8, ad 1. Aquinas assigns the requirement of perception to the moment of addition. Whether it can later be picked out separately is a different proposition. -/
theorem water_perceptible_when_added_can_fulfill_a_sign_without_being_separately_perceptible_afterward
    {C : Type}
    (cup : C)
    (seenWhenAdded identifiableAfter signifies : C → Prop)
    (addition : seenWhenAdded cup)
    (absorption : ¬ identifiableAfter cup)
    (signRule : ∀ c, seenWhenAdded c → signifies c) :
    signifies cup ∧ ¬ (∀ c, signifies c → identifiableAfter c) := by
  have sign := signRule _ addition
  exact ⟨sign,fun h => absorption (h _ sign)⟩

/-- III.74.8, arg. 2. The objection equates the loss of the water’s separate identity with never having added it. The conclusion depends on that identification of final state and prior act. -/
theorem treating_a_thing_no_longer_separately_present_as_never_added_makes_its_addition_pointless
    {C : Type}
    (cup : C)
    (staysSeparate everAdded proper : C → Prop)
    (absorbed : ¬ staysSeparate cup)
    (identification : ∀ c, everAdded c → staysSeparate c)
    (norm : ∀ c, proper c → everAdded c) :
    ¬ proper cup := fun h => absorbed (identification _ (norm _ h))

/-- III.74.8, ad 2. The reply locates the sign in incorporation itself. Water brought into the wine images the people joined to Christ. Omitting any addition removes that sign. -/
theorem an_addition_followed_by_incorporation_signifies_something_an_omission_cannot_show
    {C : Type}
    (mixed omitted : C)
    (added incorporated signifiesUnion : C → Prop)
    (action : added mixed ∧ incorporated mixed)
    (omission : ¬ added omitted)
    (signRule : ∀ c, signifiesUnion c ↔ added c ∧ incorporated c) :
    signifiesUnion mixed ∧ ¬ signifiesUnion omitted := ⟨(signRule _).2 action,fun h => omission ((signRule _).1 h).1⟩

/-- III.74.8, arg. 3. The objector transfers an adequate small amount to the barrel. The argument requires amount to be the sole condition for the incorporation sign. -/
theorem a_rule_of_sufficient_amount_alone_would_treat_a_prior_bulk_addition_as_an_addition_at_the_celebration
    {C : Type}
    (barrel : C)
    (hasSomeWater satisfiesSign : C → Prop)
    (amount : hasSomeWater barrel)
    (sufficientAlone : ∀ c, hasSomeWater c → satisfiesSign c) :
    satisfiesSign barrel := sufficientAlone _ amount

/-- III.74.8, ad 3. Aquinas ties the act of joining the water to the celebration. His reply excludes the earlier barrel case through the temporal condition on the sign. -/
theorem the_same_material_presence_can_lack_the_sign_if_the_addition_did_not_occur_in_the_celebration
    {C : Type}
    (barrel : C)
    (hasSomeWater addedAtCelebration satisfiesSign : C → Prop)
    (amount : hasSomeWater barrel)
    (earlier : ¬ addedAtCelebration barrel)
    (temporalRule : ∀ c, satisfiesSign c → addedAtCelebration c) :
    (hasSomeWater barrel ∧ ¬ satisfiesSign barrel) ∧ ¬ (∀ c, hasSomeWater c → satisfiesSign c) := by
  have lacks : ¬ satisfiesSign barrel := fun h => earlier (temporalRule _ h)
  exact ⟨⟨amount,lacks⟩,fun h => lacks (h _ amount)⟩

/-- III.74.8, s. c.. Perniciosus contrasts the reported local inversion of the ratio with the customary primacy of wine. It provides a rule of practice. -/
theorem the_decretal_rejects_predominant_water_as_contrary_to_the_received_order_of_the_two_ingredients
    {C : Type}
    (caseGiven : C)
    (waterGreater wineGreater conforms : C → Prop)
    (localPractice : waterGreater caseGiven)
    (incompatible : ∀ c, waterGreater c → ¬ wineGreater c)
    (law : ∀ c, conforms c → wineGreater c) :
    ¬ conforms caseGiven := fun h => incompatible _ localPractice (law _ h)

/-- III.74.8, co.. Aquinas considers three opinions reported by Innocent III. The account of separately subsisting water conflicts with his account of what remains. The separate terminus in water from Christ’s side would require a separate consecration. Under the given enumeration the third account remains. -/
theorem excluding_separately_remaining_water_and_a_separate_consecration_leaves_the_account_of_absorption_before_conversion
    (remaining separateTerm absorption distinctConsecration christOnly : Prop)
    (options : remaining ∨ separateTerm ∨ absorption)
    (determination : christOnly)
    (residual : remaining → ¬ christOnly)
    (independence : separateTerm → distinctConsecration)
    (commonAct : ¬ distinctConsecration) :
    absorption ∧ ¬ remaining ∧ ¬ separateTerm := by
  have first : ¬ remaining := fun h => residual h determination
  have second : ¬ separateTerm := fun h => commonAct (independence h)
  exact ⟨options.elim (fun h => (first h).elim) (fun h => h.resolve_left second),first,second⟩

end Aquinas.TheDifferenceBetweenConsecrationParticipationAndItsSign
