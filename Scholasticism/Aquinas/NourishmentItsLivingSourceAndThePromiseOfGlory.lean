import Scholasticism.Aquinas.InstrumentalPowerTheTruthOfTheUtteranceAndItsCompletion

namespace Aquinas.NourishmentItsLivingSourceAndThePromiseOfGlory

/-- III.79.1, arg. 1. The objection uses the requirement of prior life for nourishment to exclude first life. To exclude increase it also reserves all growth to confirmation. The two exclusions have different warrants. -/
theorem an_argument_excluding_both_initial_grace_and_increase_requires_the_separate_claim_that_all_increase_belongs_to_confirmation
    (firstLife increase confersGrace : Prop)
    (foodRule : ¬ firstLife)
    (confirmationOnly : ¬ increase)
    (modes : confersGrace → firstLife ∨ increase) :
    ¬ confersGrace := fun h => (modes h).elim foodRule confirmationOnly

/-- III.79.1, ad 1. Aquinas distinguishes the adult’s desire and the Church’s desire on behalf of the child. Grace already possessed before actual eating may have a relation to the sacrament through desire, and actual reception has a distinct end in union with God. -/
theorem grace_possessed_before_actual_reception_can_have_a_prior_relation_to_the_sacrament_and_still_increase_at_reception
    {T : Type}
    (before after : T)
    (desire eaten grace increased : T → Prop)
    (prior : desire before ∧ ¬ eaten before)
    (fruitOfDesire : ∀ t, desire t → grace t)
    (later : eaten after ∧ grace after)
    (unionRule : ∀ t, eaten t → grace t → increased t) :
    (grace before ∧ ¬ eaten before) ∧ increased after ∧ before ≠ after := by
  exact ⟨⟨fruitOfDesire _ prior.1,prior.2⟩,unionRule _ later.1 later.2,fun h => prior.2 (h.symm ▸ later.1)⟩

/-- III.79.1, arg. 2. The objection classifies refreshment entirely as the use of grace. It needs the exercise of charity and the conferral of grace to exclude one another. -/
theorem treating_every_spiritual_refreshment_as_exercise_alone_would_exclude_acquisition_of_grace
    {R : Type}
    (meal : R)
    (refreshes exercises confers : R → Prop)
    (food : refreshes meal)
    (use : ∀ r, refreshes r → exercises r)
    (exclusive : ∀ r, exercises r → ¬ confers r) :
    ¬ confers meal := exclusive _ (use _ food)

/-- III.79.1, ad 2. Aquinas joins Damascene’s comparison with the coal of Isaiah 6 to Gregory on divine love bearing fruit and 2 Corinthians 5 on charity impelling to action. Giving a habit and eliciting an act are therefore distinct effects that can coincide. -/
theorem receiving_charity_as_a_habit_and_being_stirred_to_its_act_can_occur_together
    {R : Type}
    (reception : R)
    (givesCharity excitesAct refreshes : R → Prop)
    (habit : givesCharity reception)
    (movement : ∀ r, givesCharity r → excitesAct r)
    (joy : ∀ r, excitesAct r → refreshes r) :
    givesCharity reception ∧ excitesAct reception ∧ refreshes reception := ⟨habit,movement _ habit,joy _ (movement _ habit)⟩

/-- III.79.1, arg. 3. The objection combines the assignment of bread to body with the soul as immediate subject of grace. It assumes the sign’s bodily reference excludes the soul from every benefit of that sign. -/
theorem allocating_bread_to_body_would_withhold_grace_only_if_the_signs_subject_were_the_only_recipient_of_any_effect
    {S P : Type}
    (bread : S)
    (body soul : P)
    (signifies benefits : S → P → Prop)
    (sign : signifies bread body)
    (difference : body ≠ soul)
    (exclusive : ∀ s x y, signifies s x → benefits s y → x = y) :
    ¬ benefits bread soul := fun h => difference (exclusive _ _ _ sign h)

/-- III.79.1, ad 3. Aquinas explicitly returns to the whole Christ under each sign. The conclusion previously established in III.76.2 permits effects in both body and soul while preserving the distinct signs and the soul’s role as immediate subject of grace. -/
theorem the_distinct_significations_of_body_and_soul_allow_both_kinds_to_benefit_both_when_each_gives_the_whole_christ
    {K P : Type}
    (bread wine : K)
    (body soul : P)
    (signifies benefits : K → P → Prop)
    (whole : K → Prop)
    (breadSign : signifies bread body)
    (wineSign : signifies wine soul)
    (breadGift : whole bread)
    (wineGift : whole wine)
    (benefit : ∀ k, whole k → benefits k body ∧ benefits k soul) :
    (signifies bread body ∧ signifies wine soul) ∧ (benefits bread body ∧ benefits bread soul) ∧ (benefits wine body ∧ benefits wine soul) := Aquinas.TheDirectGiftAndTheChangingRelationsOfBodyAndSoul.the_same_whole_gift_under_bread_and_wine_coexists_with_different_signs_for_the_good_of_body_and_soul bread wine body soul signifies benefits whole breadSign wineSign breadGift wineGift benefit

/-- III.79.1, s. c.. John 6 names the flesh given for the life of the world. The theological premise identifying the relevant life as spiritual life by grace carries the inference. -/
theorem the_promise_of_life_in_john_yields_a_grace_conclusion_once_spiritual_life_is_understood_as_life_by_grace
    {G : Type}
    (flesh : G)
    (givenForLife spiritualLife graceGiving : G → Prop)
    (scripture : givenForLife flesh)
    (reading : ∀ g, givenForLife g → spiritualLife g)
    (theological : ∀ g, spiritualLife g → graceGiving g) :
    graceGiving flesh := theological _ (reading _ scripture)

/-- III.79.1, co.. Aquinas’s first route to grace is from the person contained. Lombard IV.8 also distinguishes receiving Christ as its source from receiving merely a created increase of grace. The Passion represented, food and drink, and the many grains and grapes provide further routes in Aquinas. -/
theorem receiving_the_life_giving_principal_in_the_eucharist_is_distinct_from_receiving_only_an_effect_of_grace
    {G : Type}
    (increase christ : G)
    (received graceEffect sourceOfGrace : G → Prop)
    (increaseGiven : received increase)
    (effect : graceEffect increase)
    (person : received christ)
    (source : sourceOfGrace christ)
    (distinction : ∀ g, sourceOfGrace g → ¬ graceEffect g) :
    increase ≠ christ ∧ (∃ g, received g ∧ graceEffect g) ∧ ¬ (∀ g, received g → graceEffect g) := Lombard.receiving_the_source_of_grace_as_well_as_its_increase_exceeds_an_effect_only_account increase christ received graceEffect sourceOfGrace increaseGiven effect person source distinction

/-- III.79.2, arg. 1. The objection takes viaticum as a provision for someone still on the way. Its inference from that circumstance to absence of causal relevance needs every effect already present in full. -/
theorem the_wayfarers_present_incapacity_for_full_glory_would_exclude_the_sacrament_as_a_cause_only_if_the_effect_had_to_be_immediate
    {P : Type}
    (traveler : P)
    (hasViaticum glorified causesFutureGlory : P → Prop)
    (wayfaring : hasViaticum traveler ∧ ¬ glorified traveler)
    (immediacy : ∀ p, causesFutureGlory p → glorified p) :
    ¬ causesFutureGlory traveler := fun h => wayfaring.2 (immediacy _ h)

/-- III.79.2, ad 1. Aquinas reads 1 Kings 19 alongside Romans 8. The use of food as viaticum points to strength for the journey, without requiring possession of the destination at the time of nourishment. -/
theorem elijahs_food_precedes_his_arrival_at_horeb_and_can_strengthen_him_for_a_journey_still_to_be_completed
    {T : Type}
    (meal arrival : T)
    (strengthened atHoreb : T → Prop)
    (food : strengthened meal)
    (journey : ¬ atHoreb meal)
    (mountain : atHoreb arrival) :
    meal ≠ arrival ∧ ¬ (∀ t, strengthened t → atHoreb t) := ⟨fun h => journey (h.symm ▸ mountain),fun h => journey (h _ food)⟩

/-- III.79.2, arg. 2. Augustine’s counterexample in City of God XXI confronts a universal guarantee. The determination must distinguish the rite’s power from the recipient’s relation to it. -/
theorem an_unworthy_recipient_refutes_a_rule_guaranteeing_final_glory_from_actual_reception_alone
    {P : Type}
    (person : P)
    (receives reachesGlory : P → Prop)
    (reception : receives person)
    (loss : ¬ reachesGlory person) :
    ¬ (∀ p, receives p → reachesGlory p) := fun h => loss (h _ reception)

/-- III.79.2, ad 2. Aquinas distinguishes the sacraments from their effect in Augustine on John 6. Lombard IV.9’s distinction between contained body and signified ecclesial unity gives the same counterexample structure for an unworthy communicant. -/
theorem the_reality_of_what_is_received_and_the_loss_of_the_saving_effect_are_compatible_in_augustines_warning
    {R : Type}
    (body unity : R)
    (signifies contains receives : R → Prop)
    (savingEffect : Prop)
    (bodilySign : signifies body)
    (presence : contains body)
    (ecclesial : signifies unity)
    (uncontained : ¬ contains unity)
    (reception : ∀ x, contains x → receives x)
    (discord : ¬ receives unity)
    (fruit : savingEffect → receives unity) :
    (receives body ∧ body ≠ unity ∧ ¬ savingEffect) ∧ ¬ (receives body → savingEffect) ∧ ¬ (∀ x, signifies x → receives x) := Lombard.failure_of_salutary_effect_in_the_unworthy_recipient_does_not_remove_the_reality_of_the_body_received body unity signifies contains receives savingEffect bodilySign presence ecclesial uncontained reception discord fruit

/-- III.79.2, arg. 3. The objection contrasts reception under the alien species with enjoyment in Christ’s proper form. It assumes an instrument cannot contribute to a greater effect. -/
theorem the_lesser_mode_of_access_under_a_sign_would_exclude_an_effect_of_fuller_vision_only_if_instruments_were_limited_to_their_own_grade
    {R : Type}
    (sacrament : R)
    (givesFullVision actsAboveOwnGrade : R → Prop)
    (limit : ¬ actsAboveOwnGrade sacrament)
    (higher : ∀ r, givesFullVision r → actsAboveOwnGrade r) :
    ¬ givesFullVision sacrament := fun h => limit (higher _ h)

/-- III.79.2, ad 3. The reply invokes an instrumental cause acting beyond its own grade. III.77.3 gives the distinction between the principal’s power and the instrument’s contribution. -/
theorem receiving_under_a_sign_can_contribute_to_an_end_exceeding_the_signs_own_power_if_it_acts_instrumentally
    {A : Type}
    (sign principal : A)
    (actsThrough : A → A → Prop)
    (hasPower contributes : A → Prop)
    (mandate : actsThrough sign principal)
    (source : hasPower principal)
    (instrument : ∀ x y, actsThrough x y → hasPower y → contributes x)
    (limit : ¬ hasPower sign) :
    contributes sign ∧ ¬ (∀ a, contributes a → hasPower a) := Aquinas.ActingUnderANewConditionAndTheLossOfTheSign.an_instrument_disposing_matter_for_substantial_change_can_share_in_a_principals_power_that_exceeds_its_own sign principal actsThrough hasPower contributes mandate source instrument limit

/-- III.79.2, s. c.. John 6 predicates enduring life of the one who eats the bread. The argument identifies that eternal life with life in glory, raising the further question about the sense of eating. -/
theorem the_promise_of_eternal_life_in_john_yields_the_glory_conclusion_given_the_articles_identification_of_that_life
    {P : Type}
    (eatsSpiritually livesForever glorified : P → Prop)
    (promise : ∀ p, eatsSpiritually p → livesForever p)
    (identification : ∀ p, livesForever p → glorified p) :
    ∀ p, eatsSpiritually p → glorified p := fun p h => identification p (promise p h)

/-- III.79.2, co.. Aquinas relates the sign’s present food and unity to their perfected state in the communion of the saints. Hebrews 9 supplies the role of Christ’s death in opening the inheritance. The present stage is already a real but incomplete participation. -/
theorem the_present_unity_of_the_meal_and_its_perfected_unity_in_glory_can_share_one_object_at_two_distinct_stages
    {T G : Type}
    (journey glory : T)
    (communion : G)
    (participates fully : T → G → Prop)
    (now : participates journey communion ∧ ¬ fully journey communion)
    (consummation : fully glory communion) :
    (∃ g, participates journey g ∧ fully glory g) ∧ journey ≠ glory := ⟨⟨communion,now.1,consummation⟩,fun h => now.2 (h.symm ▸ consummation)⟩

end Aquinas.NourishmentItsLivingSourceAndThePromiseOfGlory
