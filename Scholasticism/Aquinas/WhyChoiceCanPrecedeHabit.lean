import Scholasticism.Aquinas.KnowingTheLossAndChoosingTheGain

namespace Aquinas.WhyChoiceCanPrecedeHabit

/-- I-II.78.3, arg. 1. The objection reads Aristotle’s manner of doing injustice as equivalent to the choice of an unjust object. The reply isolates ease and pleasure as additional characteristics. -/
theorem restricting_unjust_action_in_the_unjust_persons_manner_to_a_habit_transfers_to_malice_only_if_every_deliberate_wrong_has_that_manner
    {A : Type}
    (malicious characteristic habit : A → Prop)
    (reading : ∀ a, malicious a → characteristic a)
    (aristotle : ∀ a, characteristic a → habit a) :
    ∀ a, malicious a → habit a := fun a h => aristotle a (reading a h)

/-- I-II.78.3, ad 1. The reply defines the experienced unjust agent’s manner by delight and the absence of substantial resistance from reason. One may choose wrongly despite that resistance. -/
theorem choosing_an_injustice_does_not_suffice_for_the_pleasure_and_absence_of_grave_resistance_characteristic_of_a_formed_habit
    {A : Type}
    (disputed : A)
    (chooses delights resists characteristic : A → Prop)
    (choice : chooses disputed)
    (conflict : resists disputed)
    (manner : ∀ a, characteristic a → delights a ∧ ¬ resists a) :
    (chooses disputed ∧ ¬ characteristic disputed) ∧ ¬ (∀ a, chooses a → characteristic a) := by
  have n := fun h => (manner disputed h).2 conflict
  exact ⟨⟨choice,n⟩,fun all => n (all _ choice)⟩

/-- I-II.78.3, arg. 2. The objection uses Origen’s account of a gradual decline from a higher station. To conclude that a settled vice precedes the fault it needs a further principle of habituation. -/
theorem gradual_defection_would_require_a_habit_before_every_deliberate_wrong_if_all_its_relevant_antecedents_were_habits
    {A : Type}
    (deliberate : A → Prop)
    (precedes : A → A → Prop)
    (defect habit : A → Prop)
    (gradual : ∀ a, deliberate a → ∃ b, precedes b a ∧ defect b)
    (settled : ∀ b a, precedes b a → defect b → habit a) :
    ∀ a, deliberate a → habit a := by
  intro a h
  obtain ⟨b,p,d⟩ := gradual a h
  exact settled b a p d

/-- I-II.78.3, ad 2. Aquinas grants a preceding disorder. A removed restraint can supply one even when the person has no established habit of this offense. -/
theorem a_defect_preceding_a_deliberate_wrong_can_remove_a_restraint_without_first_qualifying_as_an_acquired_vice
    {A : Type}
    (onset : A)
    (lostRestraint precedingDisorder deliberate habit : A → Prop)
    (caseFacts : lostRestraint onset ∧ deliberate onset ∧ ¬ habit onset)
    (priority : ∀ a, lostRestraint a → precedingDisorder a) :
    (precedingDisorder onset ∧ deliberate onset ∧ ¬ habit onset) ∧ ¬ (∀ a, precedingDisorder a → habit a) := by
  have d := priority _ caseFacts.1
  exact ⟨⟨d,caseFacts.2⟩,fun all => caseFacts.2.2 (all _ d)⟩

/-- I-II.78.3, arg. 3. The objection starts from the will’s natural inclination to good, requires a further source for its wrong choice and divides that source into passion and habit. -/
theorem the_division_between_passion_and_habit_forces_a_habit_only_when_taken_as_exhaustive_of_acquired_inclinations
    {A : Type}
    (deliberate further passion habit : A → Prop)
    (departure : ∀ a, deliberate a → further a)
    (division : ∀ a, further a → passion a ∨ habit a)
    (contrary : ∀ a, deliberate a → ¬ passion a) :
    ∀ a, deliberate a → habit a := by
  intro a h
  exact (division a (departure a h)).resolve_left (contrary a h)

/-- I-II.78.3, ad 3. The reply appeals to cases outside the proposed division. A prior bodily disposition and the disappearance of a restraint enter through different causal routes. -/
theorem removing_a_restraint_can_defeat_the_exhaustive_division_of_inclining_conditions_into_passion_and_acquired_habit
    {A : Type}
    (released : A)
    (restraintGone inclination passion habit : A → Prop)
    (facts : restraintGone released ∧ ¬ passion released ∧ ¬ habit released)
    (unimpeded : ∀ a, restraintGone a → inclination a) :
    ¬ (∀ a, inclination a → passion a ∨ habit a) := fun all => (all _ (unimpeded _ facts.1)).elim facts.2.1 facts.2.2

/-- I-II.78.3, s. c.. The counterargument assumes an analogy between acquisition of a good and a bad habit, and begins with a good choice possible before settled virtue. -/
theorem the_analogy_from_a_good_choice_before_a_virtuous_habit_yields_only_a_particular_possible_wrong_choice_before_vice
    {A : Type}
    (good bad virtue vice : A → Prop)
    (prior : ∃ a, good a ∧ ¬ virtue a)
    (analogy : (∃ a, good a ∧ ¬ virtue a) → ∃ a, bad a ∧ ¬ vice a) :
    (∃ a, bad a ∧ ¬ vice a) ∧ ¬ (∀ a, bad a → vice a) := by
  obtain ⟨a,b,n⟩ := analogy prior
  exact ⟨⟨a,b,n⟩,fun all => n (all _ b)⟩

/-- I-II.78.3, ad 4. The fourth reply qualifies the analogy in the counterargument. Its limiting asymmetry concerns the good of nature presupposed by every culpable disorder. -/
theorem a_good_subject_can_exist_without_culpable_evil_although_every_culpable_evil_requires_a_naturally_good_subject
    {P : Type}
    (sound : P)
    (naturalGood fault : P → Prop)
    (dependence : ∀ p, fault p → naturalGood p)
    (intact : naturalGood sound ∧ ¬ fault sound) :
    (∀ p, fault p → naturalGood p) ∧ (∃ p, naturalGood p ∧ ¬ fault p) ∧ ¬ (∀ p, naturalGood p → fault p) := ⟨dependence,⟨sound,intact⟩,fun all => intact.2 (all _ intact.1)⟩

/-- I-II.78.3, co.. Aquinas distinguishes a corrupt inclination, acquired or bodily, from removal of the restraint imposed by hope of eternal life or fear of judgment. The example applies to a person restrained for that reason. -/
theorem lost_hope_or_lost_fear_can_release_a_deliberate_choice_before_a_habit_of_the_specific_offense_is_acquired
    {A : Type}
    (caseAct : A)
    (lostHope lostFear unrestrained chooses habit malicious : A → Prop)
    (caseFacts : (lostHope caseAct ∨ lostFear caseAct) ∧ chooses caseAct ∧ ¬ habit caseAct)
    (removal : ∀ a, lostHope a ∨ lostFear a → unrestrained a)
    (choice : ∀ a, unrestrained a → chooses a → malicious a) :
    (malicious caseAct ∧ ¬ habit caseAct) ∧ ¬ (∀ a, malicious a → habit a) := by
  have u := removal _ caseFacts.1
  have m := choice _ u caseFacts.2.1
  exact ⟨⟨m,caseFacts.2.2⟩,Aquinas.MoralMalice.a_removed_restraint_can_allow_malice_without_a_settled_vice unrestrained chooses habit malicious caseAct ⟨u,caseFacts.2⟩ choice⟩

end Aquinas.WhyChoiceCanPrecedeHabit
