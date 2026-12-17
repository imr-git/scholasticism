import Scholasticism.Aquinas.MoralGoodness
import Scholasticism.Aquinas.MoralLastEnd

namespace Aquinas.TheRationalPrincipleAndTheSpeciesOfTheAct

/-- I–II.18.5 co. With color and sound Aquinas illustrates different specific divisions under sense and intellect. Equality of one classification does not imply equality of the other. -/
theorem a_difference_can_specify_one_power_and_be_incidental_to_another {Kind Object : Type}
    (color sound : Object)
    (intellectual sensory : Object → Kind)
    (oneAsIntelligible : intellectual color = intellectual sound)
    (distinctForSense : sensory color ≠ sensory sound) :
    intellectual color = intellectual sound ∧ ¬ (∀ x y, intellectual x = intellectual y → sensory x = sensory y) := by
  exact ⟨oneAsIntelligible,fun rule => distinctForSense (rule _ _ oneAsIntelligible)⟩

/-- I–II.18.5 arg. 3, co. and ad 3. Under the generative power the same species of effect is possible in marriage and adultery. The acts can nonetheless differ under reason and therefore in praise and blame. -/
theorem one_generative_effect_can_follow_performances_that_differ_as_rational_actions {Act Effect Kind : Type}
    (marital adulterous : Act)
    (naturalEffect : Act → Effect)
    (moralKind : Act → Kind)
    (fits : Kind → Prop)
    (praised blamed : Act → Prop)
    (generation : naturalEffect marital = naturalEffect adulterous)
    (marriage : fits (moralKind marital))
    (adultery : ¬ fits (moralKind adulterous))
    (praise : ∀ a, fits (moralKind a) → praised a)
    (blame : ∀ a, ¬ fits (moralKind a) → blamed a) :
    naturalEffect marital = naturalEffect adulterous ∧ moralKind marital ≠ moralKind adulterous ∧ praised marital ∧ blamed adulterous := by
  have diff := Aquinas.MoralGoodness.rational_difference_distinguishes_moral_species moralKind fits marital adulterous marriage adultery
  exact ⟨generation,diff,praise _ marriage,blame _ adultery⟩

/-- I–II.18.5 arg. 2 and ad 2. Taking another’s goods has a determinate object. The privation in the choiceAct is the absence of the order the object ought to have to reason. -/
theorem privation_of_due_order_can_belong_to_a_choice_with_a_positive_object {Act Object : Type}
    (taking : Act)
    (property : Object)
    (chooses dueOrder : Act → Object → Prop)
    (positive : chooses taking property)
    (disordered : ¬ dueOrder taking property) :
    (∃ obj, chooses taking obj) ∧ ¬ (∀ a obj, chooses a obj → dueOrder a obj) := by
  exact ⟨⟨property,positive⟩,fun rule => disordered (rule _ _ positive)⟩

/-- I–II.18.5 arg. 1 and ad 1. A good and a bad person remain human. Aquinas opposes living and dead bodies as his example of what makes a difference relative to natural form. A contrast incidental to a human substance can be essential relative to reason as the principle of a moral act. -/
theorem a_different_essential_principle_changes_what_counts_as_a_specific_difference {Body Form Person Species : Type}
    (living dead : Body)
    (humanA humanB : Person)
    (formOf : Body → Form)
    (humanKind : Person → Species)
    (aliveForm : Form → Prop)
    (goodPerson : Person → Prop)
    (humanity : humanKind humanA = humanKind humanB)
    (moralContrast : goodPerson humanA ∧ ¬ goodPerson humanB)
    (life : aliveForm (formOf living))
    (death : ¬ aliveForm (formOf dead)) :
    (humanKind humanA = humanKind humanB ∧ goodPerson humanA ∧ ¬ goodPerson humanB) ∧ formOf living ≠ formOf dead := by
  exact ⟨⟨humanity,moralContrast⟩,fun eq => death (eq ▸ life)⟩

/-- I–II.18.5 s.c. The relevant Aristotelian premise is that the kinds of habits are recovered from their characteristic operations. Merely assuming that like habits produce like acts would not suffice for the inference from unlike habits. -/
theorem liberality_and_prodigality_can_elicit_distinct_kinds_of_deed {Act HabitKind Kind : Type}
    (liberality prodigality : HabitKind)
    (generous excessive : Act)
    (species : Act → Kind)
    (correspondingHabit : Kind → HabitKind)
    (properGift : correspondingHabit (species generous) = liberality)
    (improperGift : correspondingHabit (species excessive) = prodigality)
    (distinct : liberality ≠ prodigality) :
    species generous ≠ species excessive := by
  intro eq
  exact distinct (properGift.symm.trans ((congrArg correspondingHabit eq).trans improperGift))

/-- I–II.18.5 arg. 4 and ad 4. Suppose the condition changes the action from conformable to reason to repugnant to it. If the moral species determines that conformity, the two actions must differ in moral species. -/
theorem a_circumstance_that_changes_rational_conformity_cannot_leave_the_moral_kind_fixed {Act Kind Performance : Type}
    (ordinary qualifiedAct : Act)
    (outward : Act → Performance)
    (moral : Act → Kind)
    (fits : Kind → Prop)
    (samePerformance : outward ordinary = outward qualifiedAct)
    (good : fits (moral ordinary))
    (bad : ¬ fits (moral qualifiedAct)) :
    outward ordinary = outward qualifiedAct ∧ moral ordinary ≠ moral qualifiedAct := by
  exact ⟨samePerformance,fun eq => bad (eq ▸ good)⟩

/-- I–II.18.6 arg. 1, s.c. and ad 1. I–II.1.3 supplies the active and passive accounts of specification by the intended end. Where the interior act is classified on the active account, the result identifies the end as its object without making it the exterior object. -/
theorem the_intended_end_specifies_the_act_of_will_under_both_accounts_of_motion {Act Goal Kind : Type}
    (choiceAct : Act)
    (intended principle terminus : Act → Goal)
    (classify : Goal → Kind)
    (active passiveKind inner : Act → Kind)
    (source : principle choiceAct = intended choiceAct)
    (goal : terminus choiceAct = intended choiceAct)
    (fromSource : active choiceAct = classify (principle choiceAct))
    (fromTerm : passiveKind choiceAct = classify (terminus choiceAct))
    (interior : inner choiceAct = active choiceAct) :
    inner choiceAct = classify (intended choiceAct) ∧ passiveKind choiceAct = classify (intended choiceAct) := by
  obtain ⟨a,b⟩ := Aquinas.MoralLastEnd.specification_by_end choiceAct intended principle terminus classify active passiveKind source goal fromSource fromTerm
  exact ⟨interior.trans a,b⟩

/-- I–II.18.6 arg. 2, co. and ad 2. The end is accidental to the exterior act considered by itself. As the object of willing the end specifies its interior act, and the voluntary origin supplies the formal account of the commanded performance. -/
theorem one_exterior_kind_can_serve_different_interior_choices_as_in_alms_and_vainglory {Act Kind Object : Type}
    (almsForRelief almsForGlory : Act)
    (matter goal : Act → Object)
    (classMatter classGoal : Object → Kind)
    (outward : matter almsForRelief = matter almsForGlory)
    (intention : classGoal (goal almsForRelief) ≠ classGoal (goal almsForGlory)) :
    classMatter (matter almsForRelief) = classMatter (matter almsForGlory) ∧ ¬ (∀ a b, classMatter (matter a) = classMatter (matter b) → classGoal (goal a) = classGoal (goal b)) := by
  obtain ⟨same,differ⟩ := Aquinas.MoralGoodness.inner_and_outer_specification matter goal classMatter classGoal almsForRelief almsForGlory outward intention
  exact ⟨same,fun rule => differ (rule _ _ same)⟩

/-- I–II.18.6 arg. 3 and ad 3. The exterior works can have unlike kinds while the agent seeks the same end through them. One formal classification by the end coexists with that material diversity. -/
theorem several_exterior_kinds_can_be_ordered_to_one_end_of_vainglory {Act Goal Kind : Type}
    (a b : Act)
    (exterior interior : Act → Kind)
    (intended : Act → Goal)
    (byEnd : Goal → Kind)
    (actsDiffer : exterior a ≠ exterior b)
    (glory : intended a = intended b)
    (formal : ∀ x, interior x = byEnd (intended x)) :
    interior a = interior b ∧ exterior a ≠ exterior b := by
  exact ⟨(formal a).trans ((congrArg byEnd glory).trans (formal b).symm),actsDiffer⟩

/-- I–II.18.6 co., with Nicomachean Ethics V.2 and Aquinas’s commentary V.3.4. The Summa illustrates stealing to commit adultery. In the commentary the exterior adultery is committed for gain. The formal attribution in either argument follows the aim while leaving the outward act in its own kind. -/
theorem the_outward_fault_remains_when_the_agent_is_named_principally_from_another_aim {Act Fault : Type}
    (deed : Act)
    (outwardFault intendedFault : Fault)
    (byObject byPurpose principal : Act → Fault)
    (means : byObject deed = outwardFault)
    (aim : byPurpose deed = intendedFault)
    (voluntary : ∀ a, principal a = byPurpose a)
    (different : outwardFault ≠ intendedFault) :
    principal deed = intendedFault ∧ byObject deed ≠ principal deed := by
  have p := (voluntary deed).trans aim
  exact ⟨p,fun eq => different (means.symm.trans (eq.trans p))⟩

end Aquinas.TheRationalPrincipleAndTheSpeciesOfTheAct
