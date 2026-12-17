import Scholasticism.Aquinas.TheNameInExodusAndAffirmativeJudgment

namespace Aquinas.Prima

/-- ST I. 14.1, arg. 1 Science as a habit. -/
theorem knowledge_as_an_acquired_habit_would_put_an_intermediate_actuality_in_god
    (Kind : Type)
    (god : Kind)
    (hasScience hasHabit admitsUnexercisedCapacity : Kind → Prop)
    (classification : ∀ x, hasScience x → hasHabit x)
    (habit : ∀ x, hasHabit x → admitsUnexercisedCapacity x)
    (pure : ¬ admitsUnexercisedCapacity god)
    : ¬ hasScience god := fun h => pure (habit _ (classification _ h))

/-- ST I. 14.1, arg. 2 Scientific conclusions and the source of their knowledge. -/
theorem if_all_science_is_derived_from_principles_then_divine_science_would_have_a_cause
    (Kind : Type)
    (god : Kind)
    (knowsScientifically learnsFromPrinciples hasCausedCognition : Kind → Prop)
    (unrestricted : ∀ x, knowsScientifically x → learnsFromPrinciples x)
    (derivation : ∀ x, learnsFromPrinciples x → hasCausedCognition x)
    (uncaused : ¬ hasCausedCognition god)
    : ¬ knowsScientifically god := fun h => uncaused (derivation _ (unrestricted _ h))

/-- ST I. 14.1, arg. 3 Does a division of created science exhaust knowledge?. -/
theorem the_division_into_universal_and_particular_must_exhaust_all_modes_to_exclude_divine_science
    (Kind : Type)
    (god : Kind)
    (science universalMode particularMode : Kind → Prop)
    (division : ∀ x, science x → (universalMode x ∨ particularMode x))
    (beyond : ¬ universalMode god ∧ ¬ particularMode god)
    : ¬ science god := fun h => (division _ h).elim beyond.1 beyond.2

/-- ST I. 14.1, s. c. The depth of wisdom and knowledge. -/
theorem pauls_doxology_attributes_both_wisdom_and_knowledge_to_god
    (Kind : Type)
    (god : Kind)
    (creditedWithWisdom creditedWithKnowledge humanlyUnsearchable knows : Kind → Prop)
    (doxology : creditedWithWisdom god ∧ creditedWithKnowledge god ∧ humanlyUnsearchable god)
    (witness : ∀ x, creditedWithKnowledge x → knows x)
    : knows god ∧ humanlyUnsearchable god := ⟨witness _ doxology.2.1,doxology.2.2⟩

/-- ST I. 14.1, co. What receiving a form adds. -/
theorem reception_of_another_things_form_distinguishes_cognitive_from_merely_material_possession
    (Person Kind : Type)
    (perceiver objectInSense : Person)
    (ownForm : Person → Kind)
    (intentionallyReceives : Person → Kind → Prop)
    (confinedToOwnForm : Person → Prop)
    (perception : intentionallyReceives perceiver (ownForm objectInSense))
    (distinction : ownForm objectInSense ≠ ownForm perceiver)
    (narrowness : ∀ p f, confinedToOwnForm p → intentionallyReceives p f → f = ownForm p)
    : ¬ confinedToOwnForm perceiver := fun h => distinction (narrowness _ _ h perception)

/-- ST I. 14.1, co. From grades of immateriality to cognitive reach. -/
theorem the_order_of_immateriality_transfers_known_forms_to_the_highest_knower
    (Person Kind : Type)
    (god sense intellect : Person)
    (intelligible sensible : Kind)
    (knows : Person → Kind → Prop)
    (atLeastAsImmaterial : Person → Person → Prop)
    (rank : ∀ x, atLeastAsImmaterial god x)
    (reach : ∀ x y f, atLeastAsImmaterial x y → knows y f → knows x f)
    (senses : knows sense sensible)
    (intellects : knows intellect intelligible)
    (beyondSense : ¬ knows sense intelligible)
    : knows god sensible ∧ knows god intelligible ∧ ¬ (∀ f, knows god f → knows sense f) := by
  have highest := immateriality_and_cognitive_reach Person Kind god knows atLeastAsImmaterial rank reach
  exact ⟨highest _ _ senses,highest _ _ intellects,fun h => beyondSense (h _ (highest _ _ intellects))⟩

/-- ST I. 14.1, ad 1 Retaining the perfection in divine predication. -/
theorem the_perfection_of_knowing_can_be_present_without_the_created_mode_of_a_habit
    (Person Kind : Type)
    (god : Person)
    (knowledgeName : Kind)
    (pureName fromCreature : Kind → Prop)
    (perfectionFits modeFits : Kind → Person → Prop)
    (meaning : ∀ n, pureName n → perfectionFits n god)
    (origin : ∀ n, pureName n → fromCreature n)
    (restriction : ∀ n, fromCreature n → ¬ modeFits n god)
    (application : pureName knowledgeName)
    : perfectionFits knowledgeName god ∧ ¬ modeFits knowledgeName god := perfection_and_mode_of_signifying Person Kind god pureName fromCreature perfectionFits modeFits meaning origin restriction knowledgeName application

/-- ST I. 14.1, ad 2 Four intellectual names and one act. -/
theorem distinct_objects_of_intelligence_science_wisdom_and_counsel_need_not_require_distinct_divine_acts
    (Person Kind : Type)
    (principles conclusions highestCause practicalThings : Kind)
    (divineAct : Person)
    (actFor : Kind → Person)
    (single : ∀ k, actFor k = divineAct)
    (distinction : principles ≠ conclusions)
    : (actFor principles = actFor conclusions ∧ actFor highestCause = actFor practicalThings) ∧ ¬ (∀ k l, actFor k = actFor l → k = l) := ⟨⟨(single _).trans (single _).symm,(single _).trans (single _).symm⟩,fun h => distinction (h _ _ ((single _).trans (single _).symm))⟩

/-- ST I. 14.1, ad 3 The mode belongs to the knower. -/
theorem the_mode_of_a_divine_knower_does_not_follow_from_the_created_objects_it_knows
    (Person Kind : Type)
    (god creature : Person)
    (modeOf : Person → Kind)
    (modeOfKnowing : Person → Person → Kind)
    (knows : Person → Person → Prop)
    (known : knows god creature)
    (distinction : modeOf god ≠ modeOf creature)
    (knowerRule : ∀ x y, knows x y → modeOfKnowing x y = modeOf x)
    : modeOfKnowing god creature ≠ modeOf creature := fun h => distinction ((knowerRule _ _ known).symm.trans h)

/-- ST I. 14.2, arg. 1 What a return presupposes. -/
theorem the_objection_from_return_requires_complete_reversion_to_involve_departure
    (Kind : Type)
    (god : Kind)
    (knowsOwnEssence returnsCompletely hasDeparted : Kind → Prop)
    (causes : ∀ x, knowsOwnEssence x → returnsCompletely x)
    (localSense : ∀ x, returnsCompletely x → hasDeparted x)
    (immobility : ¬ hasDeparted god)
    : ¬ knowsOwnEssence god := fun h => immobility (localSense _ (causes _ h))

/-- ST I. 14.2, arg. 2 Assimilation to what is known. -/
theorem self_cognition_would_require_self_perfection_if_every_intellection_completed_a_prior_lack
    (Kind : Type)
    (god : Kind)
    (understands receivesPerfectionFrom : Kind → Kind → Prop)
    (receptive : ∀ x y, understands x y → receivesPerfectionFrom x y)
    (asymmetric : ∀ x, ¬ receivesPerfectionFrom x x)
    : ¬ understands god god := fun h => asymmetric _ (receptive _ _ h)

/-- ST I. 14.2, arg. 3 Reasoning from the image to the exemplar. -/
theorem the_inference_from_the_human_image_depends_on_transferring_a_mode_of_self_knowledge
    (Kind : Type)
    (human god : Kind)
    (imageOf : Kind → Kind → Prop)
    (requiresOtherObject : Kind → Prop)
    (likeness : imageOf human god)
    (humanMode : requiresOtherObject human)
    (transfer : ∀ x y, imageOf x y → requiresOtherObject x → requiresOtherObject y)
    : requiresOtherObject god := transfer _ _ likeness humanMode

/-- ST I. 14.2, s. c. The exception in Paul’s comparison. -/
theorem pauls_comparison_attributes_knowledge_of_divine_things_to_the_spirit_of_god
    (Person Kind : Type)
    (spirit : Person)
    (depths : Kind)
    (searches : Person → Kind → Prop)
    (knowsDivine : Person → Prop)
    (operation : searches spirit depths)
    (disclosure : ∀ p, searches p depths → knowsDivine p)
    (exceptionRule : ∀ p, knowsDivine p → p = spirit)
    : knowsDivine spirit ∧ (∀ p, knowsDivine p → p = spirit) := ⟨disclosure _ operation,exceptionRule⟩

/-- ST I. 14.2, co. Intellect and intelligible in immanent operation. -/
theorem pure_actuality_rules_out_both_absence_and_accidental_addition_of_the_intelligible_form
    (Person Kind : Type)
    (god : Person)
    (intellect species : Kind)
    (presentTo : Kind → Person → Prop)
    (understandsThrough : Person → Kind → Prop)
    (potentialToReceive : Person → Prop)
    (actual : presentTo species god)
    (pure : ¬ potentialToReceive god)
    (dependence : species ≠ intellect → potentialToReceive god)
    (operation : ∀ x f, presentTo f x → understandsThrough x f)
    : presentTo intellect god ∧ understandsThrough god intellect := by
  have same : species = intellect := Classical.byContradiction (fun h => pure (dependence h))
  exact self_understanding_through_its_own_form Person Kind god intellect species presentTo understandsThrough actual same operation

/-- ST I. 14.2, ad 1 Return as subsistence. -/
theorem the_complete_return_in_the_book_of_causes_has_a_subsisting_subject_without_local_motion
    (Kind : Type)
    (god : Kind)
    (subsists cognitive moves returnsInSubstance knowsSelf : Kind → Prop)
    (divine : subsists god ∧ cognitive god ∧ ¬ moves god)
    (substantial : ∀ x, subsists x → returnsInSubstance x)
    (independence : ∀ x, cognitive x → subsists x → knowsSelf x)
    : knowsSelf god ∧ returnsInSubstance god ∧ ¬ moves god := ⟨independence _ divine.2.1 divine.1,substantial _ divine.1,divine.2.2⟩

/-- ST I. 14.2, ad 2 Two senses of being moved. -/
theorem immanent_actuality_does_not_require_the_receptive_change_of_an_imperfect_intellect
    (Kind : Type)
    (god : Kind)
    (understands inPotency receivesPerfection : Kind → Prop)
    (act : understands god)
    (pure : ¬ inPotency god)
    (reception : ∀ x, receivesPerfection x → inPotency x)
    : understands god ∧ ¬ receivesPerfection god := ⟨act,fun h => pure (reception _ h)⟩

/-- ST I. 14.2, ad 3 Human reflection through an act. -/
theorem the_human_intellect_knows_its_power_through_an_act_but_pure_act_requires_no_received_species
    (Kind : Type)
    (human god : Kind)
    (knowsObject knowsOwnAct knowsPower needsReceivedSpecies isPotential : Kind → Prop)
    (objectKnown : knowsObject human)
    (reflection : ∀ x, knowsObject x → knowsOwnAct x)
    (powerRule : ∀ x, knowsOwnAct x → knowsPower x)
    (dependence : ∀ x, needsReceivedSpecies x → isPotential x)
    (pure : ¬ isPotential god)
    : knowsPower human ∧ ¬ needsReceivedSpecies god := ⟨powerRule _ (reflection _ objectKnown),fun h => pure (dependence _ h)⟩

end Aquinas.Prima
