import Scholasticism.Aquinas.WhyChoiceCanPrecedeHabit

namespace Aquinas.TheThreeGroundsForComparingMaliceAndPassion

/-- I-II.78.4, arg. 1. The objection regards the end as the principle in doing and supposes that greater ignorance there gives a greater excuse. -/
theorem worse_ignorance_of_the_practical_end_would_excuse_more_only_if_the_measure_of_error_always_measured_the_excuse
    {A : Type}
    (malicious passionate : A)
    (principleIgnorance worseError greaterExcuse : A → A → Prop)
    (relative : principleIgnorance malicious passionate)
    (measure : ∀ a b, principleIgnorance a b → worseError a b)
    (universalExcuse : ∀ a b, worseError a b → greaterExcuse a b) :
    greaterExcuse malicious passionate := universalExcuse _ _ (measure _ _ relative)

/-- I-II.78.4, ad 1. The reply refers back to the ignorance of choice. A person can recognize the loss but rank it as worth accepting. A worse ranking does not establish a greater excuse. -/
theorem error_in_ranking_the_loss_can_follow_a_deliberate_choice_without_absorbing_the_choice_into_an_excusing_ignorance
    {A : Type}
    (chooser : A)
    (knowsWrong acceptsLoss judgesWorthwhile judgesWell excusedForUnawareness : A → Prop)
    (agency : knowsWrong chooser ∧ acceptsLoss chooser)
    (preference : ∀ a, acceptsLoss a → judgesWorthwhile a)
    (norm : ∀ a, knowsWrong a → judgesWorthwhile a → ¬ judgesWell a)
    (excuse : ∀ a, excusedForUnawareness a → ¬ knowsWrong a) :
    (¬ judgesWell chooser ∧ ¬ excusedForUnawareness chooser) ∧ ¬ (∀ a, ¬ judgesWell a → excusedForUnawareness a) := by
  have r := Aquinas.KnowingTheLossAndChoosingTheGain.recognizing_what_is_wrong_and_choosing_it_as_worth_its_cost_can_coexist chooser knowsWrong acceptsLoss judgesWorthwhile judgesWell agency preference norm
  have n := fun e => excuse chooser e r.1.1
  exact ⟨⟨r.1.2,n⟩,fun all => n (all _ r.1.2)⟩

/-- I-II.78.4, arg. 2. The objection transfers to a habit the exculpatory effect attributed to pressure by a passion. It needs a general transfer principle. -/
theorem a_stronger_habit_would_excuse_more_than_passion_if_every_stronger_inclination_counted_like_stronger_external_pressure
    {A : Type}
    (habit feeling : A)
    (stronger lessOwned lessCulpable : A → A → Prop)
    (intensity : stronger habit feeling)
    (pressure : ∀ x y, stronger x y → lessOwned x y)
    (excuse : ∀ x y, lessOwned x y → lessCulpable x y) :
    lessCulpable habit feeling := excuse _ _ (pressure _ _ intensity)

/-- I-II.78.4, ad 2. Aquinas compares the source of an inclination relative to the will itself. Intensity alone does not entail an alien source or the same reduction in voluntariness. -/
theorem an_inclination_from_within_the_will_can_be_stronger_than_a_passion_without_being_more_external
    {A : Type}
    (habitual passionate : A)
    (intrinsicSource quasiExternal : A → Prop)
    (stronger : A → A → Prop)
    (sources : intrinsicSource habitual ∧ quasiExternal passionate)
    (difference : ∀ a, intrinsicSource a → ¬ quasiExternal a)
    (intensity : stronger habitual passionate) :
    (stronger habitual passionate ∧ ¬ quasiExternal habitual) ∧ ¬ (∀ x y, stronger x y → quasiExternal y → quasiExternal x) := by
  have n := difference _ sources.1
  exact ⟨⟨intensity,n⟩,fun all => n (all _ _ intensity sources.2)⟩

/-- I-II.78.4, arg. 3. The objection appeals to the fact of choosing in an agent driven by passion as well as in deliberate malice. -/
theorem sharing_the_presence_of_choice_would_equalize_two_faults_only_if_the_presence_of_choice_exhausted_their_relevant_difference
    {A : Type}
    (malicious passionate : A)
    (chooses : A → Prop)
    (equalGravity : A → A → Prop)
    (bothChoose : chooses malicious ∧ chooses passionate)
    (sufficient : ∀ x y, chooses x → chooses y → equalGravity x y) :
    equalGravity malicious passionate := sufficient _ _ bothChoose.1 bothChoose.2

/-- I-II.78.4, ad 3. The agent would choose otherwise outside the passion. Choice occurs in both cases, but takes priority as the source in the case of malice. -/
theorem a_wrong_choice_under_passion_can_be_made_by_the_agent_without_choice_being_its_first_principle
    {A : Type}
    (malicious passionate : A)
    (chooses wouldChooseApart inducedByPassion choiceFirst : A → Prop)
    (cases : (chooses malicious ∧ choiceFirst malicious) ∧ (chooses passionate ∧ ¬ wouldChooseApart passionate))
    (account : ∀ a, chooses a → ¬ wouldChooseApart a → inducedByPassion a)
    (priority : ∀ a, inducedByPassion a → ¬ choiceFirst a) :
    (choiceFirst malicious ∧ chooses passionate ∧ ¬ choiceFirst passionate) ∧ ¬ (∀ a, chooses a → choiceFirst a) := by
  have n := priority _ (account _ cases.2.1 cases.2.2)
  exact ⟨⟨cases.1.2,cases.2.1,n⟩,fun all => n (all _ cases.2.1)⟩

/-- I-II.78.4, s. c.. The second use of Job 34 adds punishment of people with access to knowledge. The comparison of guilt rests on the premise that a deserved increase in punishment reflects gravity. -/
theorem elihus_judgment_on_those_who_would_not_understand_reaches_greater_fault_only_with_a_principle_relating_increased_penalty_to_guilt
    {P : Type}
    (person : P)
    (couldKnow refuses turnsAway sins greaterPenalty greaterFault : P → Prop)
    (witness : couldKnow person ∧ refuses person ∧ turnsAway person)
    (fault : ∀ p, turnsAway p → sins p)
    (elihu : ∀ p, couldKnow p → refuses p → sins p → greaterPenalty p)
    (proportion : ∀ p, greaterPenalty p → greaterFault p) :
    ∃ p, couldKnow p ∧ refuses p ∧ sins p ∧ greaterFault p := by
  have r := Aquinas.KnowingTheLossAndChoosingTheGain.elihus_description_of_those_who_turn_away_and_will_not_understand_supplies_a_case_of_deliberate_wrong person couldKnow refuses turnsAway sins witness fault
  obtain ⟨p,k,w,s⟩ := r.1
  exact ⟨p,k,w,s,proportion _ (elihu _ k w s)⟩

/-- I-II.78.4, co.. The first comparison assumes other things equal. Continuity belongs to the habitual case. The third ground compares a corrupt end with a good purpose momentarily impeded. -/
theorem closer_voluntary_ownership_enduring_disposition_and_corruption_of_the_practical_end_supply_different_comparisons
    {A : Type}
    (malicious passionate : A)
    (otherThingsEqual closerToWill longer greaterGravity moreDanger : A → A → Prop)
    (enduring passing corruptEnd interrupted : A → Prop)
    (comparison : otherThingsEqual malicious passionate ∧ closerToWill malicious passionate)
    (ownership : ∀ x y, otherThingsEqual x y → closerToWill x y → greaterGravity x y)
    (dispositions : enduring malicious ∧ passing passionate)
    (duration : ∀ x y, enduring x → passing y → longer x y)
    (direction : corruptEnd malicious ∧ interrupted passionate)
    (principle : ∀ x y, corruptEnd x → interrupted y → moreDanger x y) :
    greaterGravity malicious passionate ∧ longer malicious passionate ∧ moreDanger malicious passionate := ⟨ownership _ _ comparison.1 comparison.2,duration _ _ dispositions.1 dispositions.2,Aquinas.MoralMalice.a_defect_at_the_end_is_graver_than_temporary_interruption corruptEnd interrupted moreDanger malicious passionate direction.1 direction.2 principle⟩

end Aquinas.TheThreeGroundsForComparingMaliceAndPassion
