import Scholasticism.Aquinas.DeliberationPromiseAndTheScopeOfAVowDisputed
import Scholasticism.Lombard.SeparatedSpousesStatusAndVowsArguments

namespace Aquinas.FreeCommitmentAndTheGoodPromisedDisputed

/-- II-II.88.4, arg. 1. The objector values freedom as a gift of God. A vow would diminish it if every constraint on future choice destroyed that good. -/
theorem the_liberty_objection_treats_self_imposed_necessity_as_a_loss_of_the_good_of_freedom
    {A : Type}
    (bindsFutureChoice preservesFreedom : A → Prop)
    (vow : A)
    (commitment : bindsFutureChoice vow)
    (assumption : ∀ a, bindsFutureChoice a → ¬ preservesFreedom a) :
    ¬ preservesFreedom vow := assumption vow commitment

/-- II-II.88.4, arg. 2. The objection cites Augustine on the consequence of breaking a commitment. Lombard’s earlier before-and-after theorem gives the change in permission. The inference from this new risk to the imprudence of vowing is a further step. -/
theorem a_vow_can_render_a_later_abandonment_wrong_although_the_person_could_have_omitted_the_act_before_promising
    {S : Type}
    (before after : S)
    (underVow omissionPermitted : S → Prop)
    (earlier : omissionPermitted before)
    (promise : underVow after)
    (undertaking : ∀ s, underVow s → ¬ omissionPermitted s) :
    ¬ omissionPermitted after ∧ before ≠ after ∧ ¬ (∀ s t, omissionPermitted s → omissionPermitted t) := Lombard.the_prior_vow_can_change_the_licitness_of_an_act_previously_open_to_the_person before after underVow omissionPermitted earlier promise undertaking

/-- II-II.88.4, arg. 3. The objection cites Paul’s precept of imitation and notes no express record of a vow of Christ or the apostles. Its conclusion needs a warrant connecting absence of explicit narrative to unfitness. -/
theorem silence_about_a_vow_in_an_exemplary_life_rules_out_every_fitting_vow_only_under_an_exhaustive_rule_of_imitation
    {A : Type}
    (expresslyRecorded fittingForImitation : A → Prop)
    (vow : A)
    (silence : ¬ expresslyRecorded vow)
    (exhaustiveness : ∀ a, fittingForImitation a → expresslyRecorded a) :
    ¬ fittingForImitation vow := fun h => silence (exhaustiveness vow h)

/-- II-II.88.4, s. c.. The contrary cites the instruction to vow and pay. A command or counsel commending such a commitment supplies an instance in which vowing is fitting. -/
theorem the_psalms_counsel_to_vow_and_pay_supplies_an_authorized_instance_of_vowing
    {A : Type}
    (commendedByPsalm fitting : A → Prop)
    (vow : A)
    (psalm : commendedByPsalm vow)
    (commendation : ∀ a, commendedByPsalm a → fitting a) :
    ∃ a, commendedByPsalm a ∧ fitting a := ⟨vow, psalm, commendation vow psalm⟩

/-- II-II.88.4, ad 1. The reply invokes the blessed as persons whose freedom coexists with stability in good. Their case refutes equating freedom with a continuing ability to sin. -/
theorem a_will_confirmed_in_good_can_preserve_freedom_under_a_description_distinct_from_openness_to_sin
    {P : Type}
    (free canSin : P → Prop)
    (blessed : P)
    (freedom : free blessed)
    (confirmed : ¬ canSin blessed) :
    ¬ (∀ p, free p → canSin p) := fun h => confirmed (h blessed freedom)

/-- II-II.88.4, ad 2. Aquinas distinguishes danger attached to what one does from danger incurred by failing in it. The latter can accompany a fitting commitment. -/
theorem danger_arising_from_abandoning_an_undertaking_does_not_make_the_undertaking_itself_intrinsically_dangerous
    {A : Type}
    (dangerousInItself dangerUponFailure fitting : A → Prop)
    (undertaking : A)
    (failure : dangerUponFailure undertaking)
    (intrinsic : ¬ dangerousInItself undertaking)
    (benefit : fitting undertaking) :
    (∃ a, dangerUponFailure a ∧ fitting a) ∧ ¬ (∀ a, dangerUponFailure a → dangerousInItself a) := ⟨⟨undertaking, failure, benefit⟩, fun h => intrinsic (h undertaking failure)⟩

/-- II-II.88.4, ad 3. The reply attributes to Christ a human will already confirmed in good. The lack of need for further confirmation in that case does not generalize to every human will. -/
theorem the_christological_reply_distinguishes_a_will_already_confirmed_from_one_steadied_by_a_promise
    {P : Type}
    (confirmed needsSteadying : P → Prop)
    (christ pilgrim : P)
    (christology : confirmed christ)
    (fullness : ∀ p, confirmed p → ¬ needsSteadying p)
    (wayfarer : needsSteadying pilgrim) :
    ¬ needsSteadying christ ∧ ¬ (∀ p, ¬ needsSteadying p) := ⟨fullness christ christology, fun h => h pilgrim wayfarer⟩

/-- II-II.88.5, arg. 1. The objection notes that works of different virtues may be vowed. Its classification requires a promise to have precisely the same immediate virtue as its material performance. -/
theorem the_objector_assumes_the_virtue_eliciting_the_deed_must_also_elicit_every_promise_to_do_it
    {A V : Type}
    (promiseVirtue deedVirtue : A → V)
    (vow : A)
    (abstinence : V)
    (matter : deedVirtue vow = abstinence)
    (identification : ∀ a, promiseVirtue a = deedVirtue a) :
    promiseVirtue vow = abstinence := (identification vow).trans matter

/-- II-II.88.5, arg. 2. The objection argues that the vower has only promised and hence has offered nothing. The inference requires every offering to be an already performed deed. -/
theorem the_objection_from_a_deed_not_yet_done_identifies_all_offering_with_finished_performance
    {A : Type}
    (completedDeed offersSomething : A → Prop)
    (promise : A)
    (future : ¬ completedDeed promise)
    (restriction : ∀ a, offersSomething a → completedDeed a) :
    ¬ offersSomething promise := fun h => future (restriction promise h)

/-- II-II.88.5, arg. 3. The objection notes the promise of obedience to a superior. Assigning worship to the superior requires the immediate recipient of that promise to be the final addressee of the vow. -/
theorem the_objection_regarding_a_superior_treats_the_institutional_recipient_as_the_final_addressee_of_the_vow
    {A P : Type}
    (immediatePromiseTo finalVowTo : A → P)
    (profession : A)
    (superior : P)
    (obedience : immediatePromiseTo profession = superior)
    (identification : ∀ a, finalVowTo a = immediatePromiseTo a) :
    finalVowTo profession = superior := (identification profession).trans obedience

/-- II-II.88.5, s. c.. The contrary cites Isaiah 19 on worship with gifts and vows made and paid to the Lord. The scriptural use supplies the relevant class membership. -/
theorem isaiah_places_vows_to_the_lord_among_acts_of_worship
    {A : Type}
    (vowedToLord includedInWorship : A → Prop)
    (vow : A)
    (promise : vowedToLord vow)
    (isaiah : ∀ a, vowedToLord a → includedInWorship a) :
    ∃ a, vowedToLord a ∧ includedInWorship a := ⟨vow, promise, isaiah vow promise⟩

/-- II-II.88.5, ad 1. The reply distinguishes the matter promised from the act of promising it to God. The latter has its own direct reference to divine service. -/
theorem promising_an_act_of_another_virtue_to_god_can_itself_belong_to_religion
    {A : Type}
    (promisedToGod orderedToDivineService actOfReligion : A → Prop)
    (vow : A)
    (promise : promisedToGod vow)
    (endOfPromise : ∀ a, promisedToGod a → orderedToDivineService a)
    (worship : ∀ a, orderedToDivineService a → actOfReligion a) :
    actOfReligion vow := Aquinas.VowsAndPromise.vowing_refers_a_promised_work_to_divine_service promisedToGod orderedToDivineService actOfReligion vow promise endOfPromise worship

/-- II-II.88.5, ad 2. Aquinas explains gratitude to someone who promises by an undertaking already given. The effect can remain future although its promissory ground is present. -/
theorem self_obligation_can_already_be_present_in_a_promise_while_the_actual_gift_remains_future
    {A : Type}
    (promises boundToGive hasDelivered : A → Prop)
    (undertaking : A)
    (promise : promises undertaking)
    (debt : ∀ a, promises a → boundToGive a)
    (future : ¬ hasDelivered undertaking) :
    boundToGive undertaking ∧ ¬ hasDelivered undertaking := ⟨debt undertaking promise, future⟩

/-- II-II.88.5, ad 3. The reply distinguishes the divine addressee of the vow from the human addressee of the obligation one vows to fulfill. Both relations can hold in one profession. -/
theorem a_vow_to_god_can_have_as_its_object_the_fulfillment_of_a_promise_made_to_a_superior
    {A P : Type}
    (promisesTo vowsTo : A → P → Prop)
    (profession : A)
    (superior god : P)
    (obedience : promisesTo profession superior)
    (dedication : vowsTo profession god)
    (distinction : superior ≠ god) :
    ∃ a p q, promisesTo a p ∧ vowsTo a q ∧ p ≠ q := ⟨profession, superior, god, obedience, dedication, distinction⟩

/-- II-II.88.6, arg. 1. The objector cites a warning against making voluntary fasting unwilling under necessity. Applying it to a vow requires every vow to entail unwilling performance. -/
theorem the_prosper_objection_requires_self_binding_to_have_the_same_effect_on_willingness_as_coercion
    {A : Type}
    (freelyVowed compelled performedWillingly : A → Prop)
    (deed : A)
    (vow : freelyVowed deed)
    (conflation : ∀ a, freelyVowed a → compelled a)
    (coercion : ∀ a, compelled a → ¬ performedWillingly a) :
    ¬ performedWillingly deed := coercion deed (conflation deed vow)

/-- II-II.88.6, arg. 2. The objection cites 2 Corinthians 9 and notes that some people perform sorrowfully. A case involving sorrow does not by itself determine the disposition of every vower. -/
theorem the_argument_from_the_cheerful_giver_requires_all_fulfillment_under_vow_to_involve_sorrow
    {A : Type}
    (vowed sorrowful : A → Prop)
    (reluctant joyful : A)
    (first : vowed reluctant)
    (regret : sorrowful reluctant)
    (second : vowed joyful)
    (willing : ¬ sorrowful joyful) :
    (∃ a, vowed a ∧ sorrowful a) ∧ ¬ (∀ a, vowed a → sorrowful a) := ⟨⟨reluctant, first, regret⟩, fun h => willing (h joyful second)⟩

/-- II-II.88.6, arg. 3. The objector claims that doing the work already confirms the will as fully as possible. Extending present determination to a later occasion requires an additional persistence premise. -/
theorem present_performance_fixes_the_present_deed_without_settling_the_agents_future_choices
    {T : Type}
    (firmForThisAct boundForFuture : T → Prop)
    (present : T)
    (performance : firmForThisAct present)
    (noUndertaking : ¬ boundForFuture present) :
    ¬ (∀ t, firmForThisAct t → boundForFuture t) := fun h => noUndertaking (h present performance)

/-- II-II.88.6, s. c.. The contrary distinguishes the counsel to undertake the vow from the counsel to do the good work. Someone doing both can fulfill two counsels. -/
theorem vowing_and_paying_can_fulfill_two_distinct_counsels_in_the_psalm_gloss
    {A : Type}
    (counselOfVowing counselOfDoing : A → Prop)
    (undertaking work : A)
    (first : counselOfVowing undertaking)
    (second : counselOfDoing work)
    (distinction : undertaking ≠ work) :
    ∃ a b, counselOfVowing a ∧ counselOfDoing b ∧ a ≠ b := ⟨undertaking, work, first, second, distinction⟩

/-- II-II.88.6, ad 1. Aquinas distinguishes externally imposed necessity from the constancy of a will that has bound itself. Voluntariness of the undertaking is the feature relevant to devotion. -/
theorem a_vow_freely_made_can_confirm_the_will_even_though_externally_compelled_performance_would_be_unwilling
    {A : Type}
    (freelyVowed steadiesWill compelledFromOutside : A → Prop)
    (vow : A)
    (choice : freelyVowed vow)
    (confirmation : ∀ a, freelyVowed a → steadiesWill a)
    (free : ¬ compelledFromOutside vow) :
    steadiesWill vow ∧ ¬ compelledFromOutside vow := ⟨confirmation vow choice, free⟩

/-- II-II.88.6, ad 2. The reply allows sorrow about the act considered in itself alongside a continuing will to fulfill the vow. The two attitudes concern different objects. -/
theorem reluctance_about_the_material_deed_can_coexist_with_a_willing_intention_to_keep_ones_promise
    {A : Type}
    (reluctantAboutDeed intendsKeepingVow : A → Prop)
    (observance : A)
    (sorrow : reluctantAboutDeed observance)
    (fidelity : intendsKeepingVow observance) :
    ¬ (∀ a, reluctantAboutDeed a → ¬ intendsKeepingVow a) := fun h => h observance sorrow fidelity

/-- II-II.88.6, ad 3. Aquinas distinguishes the single act in performance from the vower’s commitment beyond that occasion. The action and future choice have separate temporal scopes. -/
theorem one_performance_can_be_finished_today_without_committing_the_agent_to_the_same_work_tomorrow
    {T : Type}
    (performs boundOnOccasion : T → Prop)
    (present future : T)
    (now : performs present)
    (laterOpen : ¬ boundOnOccasion future) :
    (∃ t, performs t) ∧ ¬ (∀ t, boundOnOccasion t) := ⟨⟨present, now⟩, fun h => laterOpen (h future)⟩

end Aquinas.FreeCommitmentAndTheGoodPromisedDisputed
