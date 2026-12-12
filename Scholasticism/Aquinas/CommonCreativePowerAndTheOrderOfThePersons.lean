import Scholasticism.Aquinas.WhyACreatedInstrumentCannotConferBeingAbsolutely

namespace Aquinas.Prima

/-- ST I. 45.6, arg. 1 Which conclusion follows from priority. -/
theorem priority_of_a_personal_procession_cannot_by_itself_assign_an_external_effect_exclusively_to_one_person
    (Kind Person : Type)
    (personal creaturely : Kind)
    (father son : Person)
    (grounds : Kind → Kind → Prop)
    (actsIn : Person → Kind → Prop)
    (priorGround : grounds personal creaturely)
    (shared : actsIn father creaturely ∧ actsIn son creaturely)
    (distinction : son ≠ father)
    : (grounds personal creaturely ∧ actsIn father creaturely) ∧ ¬ (∀ p, actsIn p creaturely → p = father) := ⟨⟨priorGround,shared.1⟩,fun law => distinction (law _ shared.2)⟩

/-- ST I. 45.6, arg. 2 Maker, through whom and giver of life. -/
theorem the_creeds_three_descriptions_can_differ_while_their_bearers_share_one_causal_work
    (Kind Person : Type)
    (father son spirit : Person)
    (clause operation : Person → Kind)
    (wording : clause father ≠ clause son ∧ clause son ≠ clause spirit)
    (action : operation father = operation son ∧ operation son = operation spirit)
    : (clause father ≠ clause son ∧ operation father = operation spirit) ∧ ¬ (∀ x y, clause x ≠ clause y → operation x ≠ operation y) := ⟨⟨wording.1,action.1.trans action.2⟩,fun law => law _ _ wording.1 action.1⟩

/-- ST I. 45.6, arg. 3 A further challenge to appropriation. -/
theorem the_common_causality_of_the_attributes_does_not_decide_which_one_best_expresses_a_given_effect
    (Kind Person : Type)
    (wisdom power : Kind)
    (orderedWork : Person)
    (causal fitting : Kind → Person → Prop)
    (both : causal wisdom orderedWork ∧ causal power orderedWork)
    (asOrder : fitting wisdom orderedWork ∧ ¬ fitting power orderedWork)
    : (∃ x, causal x orderedWork ∧ fitting x orderedWork) ∧ ¬ (∀ x y, causal x orderedWork → causal y orderedWork → (fitting x orderedWork ↔ fitting y orderedWork)) := ⟨⟨wisdom,both.1,asOrder.1⟩,fun law => asOrder.2 ((law _ _ both.1 both.2).1 asOrder.1)⟩

/-- ST I. 45.6, s. c. Dionysius on common causal names. -/
theorem the_evangelical_testimonies_collected_by_dionysius_give_all_three_persons_the_work_of_giving_life
    (Person : Type)
    (father son spirit : Person)
    (givesLife : Person → Prop)
    (johnFive : givesLife father ∧ givesLife son)
    (johnSix : givesLife spirit)
    (persons : father ≠ spirit)
    : (givesLife father ∧ givesLife son ∧ givesLife spirit) ∧ ¬ (∀ p, givesLife p → p = spirit) := ⟨⟨johnFive.1,johnFive.2,johnSix⟩,fun onlySpirit => persons (onlySpirit _ johnFive.1)⟩

/-- ST I. 45.6, co. The principle of creating considered from its effect. -/
theorem the_one_essence_as_principle_of_being_yields_one_creative_power_in_three_distinct_persons
    (Person Kind : Type)
    (father son spirit : Person)
    (nature creativePower : Person → Kind)
    (powerFrom : Kind → Kind)
    (unity : nature father = nature son ∧ nature son = nature spirit)
    (action : ∀ p, creativePower p = powerFrom (nature p))
    (personal : father ≠ son)
    : (creativePower father = creativePower son ∧ creativePower son = creativePower spirit) ∧ ¬ (∀ x y, creativePower x = creativePower y → x = y) := by
  have power := one_creative_principle_common_to_the_persons Person Kind father son spirit nature powerFrom creativePower unity action
  exact ⟨power,fun individual => personal (individual _ _ power.1)⟩

/-- ST I. 45.6, co. Production through Word and Love. -/
theorem the_word_and_love_in_the_artisan_account_ground_the_known_form_and_the_willed_work_in_one_production
    (Person Kind : Type)
    (work : Person)
    (effect : Person → Prop)
    (plan : Person → Kind)
    (produces chosen : Kind → Person → Prop)
    (knownForm : Kind → Prop)
    (art : ∀ x, effect x → knownForm (plan x))
    (willing : ∀ x, effect x → chosen (plan x) x)
    (making : ∀ f x, knownForm f → chosen f x → produces f x)
    (produced : effect work)
    : (∃ f, knownForm f ∧ chosen f work ∧ produces f work) ∧ ¬ (∀ f, produces f work → ¬ chosen f work) := by
  have jointly := a_produced_work_has_a_known_plan_and_a_determination_of_will_under_the_artisan_account Person Kind work effect plan produces chosen knownForm art willing making produced
  obtain ⟨f,known,willed,made⟩ := jointly
  exact ⟨⟨f,known,willed,made⟩,fun law => law _ made willed⟩

/-- ST I. 45.6, ad 1 The sense in which procession is a cause. -/
theorem word_and_love_can_ground_the_mode_of_one_external_work_without_making_its_power_exclusive
    (Kind Person : Type)
    (work : Kind)
    (father son : Person)
    (planned willed realized : Kind → Prop)
    (doesWork : Person → Kind → Prop)
    (produced : realized work)
    (operation : ∀ w, realized w → planned w ∧ willed w)
    (common : doesWork father work ∧ doesWork son work)
    (personal : son ≠ father)
    : (planned work ∧ willed work) ∧ ¬ (∀ a, doesWork a work → a = father) := ⟨operation _ produced,fun exclusive => personal (exclusive _ common.2)⟩

/-- ST I. 45.6, ad 2 Source of the power and extent of the work. -/
theorem the_sons_receiving_his_power_establishes_an_order_in_the_same_shared_work
    (Person Kind : Type)
    (father son : Person)
    (creation : Kind)
    (actsByOwnPower received powerFromSelf : Person → Prop)
    (works : Person → Kind → Prop)
    (exercise : actsByOwnPower son)
    (birth : received son)
    (underived : ∀ p, powerFromSelf p → ¬ received p)
    (scope : ∀ w, works father w → works son w)
    (creator : works father creation)
    : (works father creation ∧ works son creation) ∧ (actsByOwnPower son ∧ ¬ powerFromSelf son) := by
  have order := the_son_can_act_by_his_own_power_received_from_the_father_in_every_work_the_father_does Person Kind father son actsByOwnPower received powerFromSelf works exercise birth underived scope
  exact ⟨⟨creator,order.1 _ creator⟩,exercise,order.2.1⟩

/-- ST I. 45.6, ad 2 A second account of the creedal language. -/
theorem three_aspects_of_the_creative_work_fit_its_attribution_to_power_wisdom_and_goodness
    (Kind Person : Type)
    (making ordering governing power wisdom goodness : Kind)
    (father son spirit : Person)
    (aspect : Kind → Kind)
    (attributed : Kind → Person)
    (works : (aspect making = power ∧ aspect ordering = wisdom) ∧ aspect governing = goodness)
    (persons : (attributed power = father ∧ attributed wisdom = son) ∧ attributed goodness = spirit)
    : (attributed (aspect making) = father ∧ attributed (aspect ordering) = son) ∧ attributed (aspect governing) = spirit := by
  exact ⟨⟨(congrArg attributed works.1.1).trans persons.1.1,(congrArg attributed works.1.2).trans persons.1.2⟩,(congrArg attributed works.2).trans persons.2⟩

/-- ST I. 45.6, ad 3 Selecting the attribute that expresses the effect. -/
theorem a_common_divine_source_is_compatible_with_specific_references_of_order_justification_and_creation
    (Kind Person : Type)
    (order justification creation : Person)
    (wisdom mercy power : Kind)
    (properConsideration : Person → Kind)
    (divineWork : Person → Prop)
    (works : divineWork order ∧ divineWork justification ∧ divineWork creation)
    (fitting : (properConsideration order = wisdom ∧ properConsideration justification = mercy) ∧ properConsideration creation = power)
    (difference : wisdom ≠ power)
    : (∃ x, divineWork x ∧ properConsideration x = mercy) ∧ ¬ (∀ x y, divineWork x → divineWork y → properConsideration x = properConsideration y) := ⟨⟨justification,works.2.1,fitting.1.2⟩,fun uniform => difference (fitting.1.1.symm.trans ((uniform _ _ works.1 works.2.2).trans fitting.2))⟩

end Aquinas.Prima
