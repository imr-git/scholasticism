import Scholasticism.Aquinas.DelightInTheThoughtAndDelightInTheActThoughtOf

namespace Aquinas.TheMeasureOfDeliberationAndTheRevealedResurrection

/-- I-II.74.9, arg. 1. The objection moves from higher reason’s adherence to eternal reasons to the claim that any disorder of the power breaks that adherence. -/
theorem the_eternal_object_of_higher_reason_makes_every_fault_mortal_only_if_every_failure_of_its_direction_is_an_aversion_from_that_object
    {A : Type}
    (decision : A)
    (higherFault turnsAway mortal : A → Prop)
    (caseOfFault : higherFault decision)
    (totalAversion : ∀ a, higherFault a → turnsAway a)
    (mortalRule : ∀ a, turnsAway a → mortal a) :
    mortal decision := mortalRule _ (totalAversion _ caseOfFault)

/-- I-II.74.9, arg. 2. The objection treats every illness of the heart as fatal and uses higher reason’s role in spiritual life to transfer that unqualified claim. -/
theorem the_heart_analogy_yields_a_universal_mortal_classification_only_if_every_disorder_touching_a_principle_destroys_that_principle
    {A : Type}
    (event : A)
    (touchesPrinciple destroysPrinciple mortal : A → Prop)
    (nearPrinciple : touchesPrinciple event)
    (purported : ∀ a, touchesPrinciple a → destroysPrinciple a)
    (destructive : ∀ a, destroysPrinciple a → mortal a) :
    mortal event := destructive _ (purported _ nearPrinciple)

/-- I-II.74.9, ad 2. Aquinas distinguishes his period’s account of disease in the substance of the heart from a defect of motion or of something surrounding it. Its moral application distinguishes a secondary disorder from loss of the final orientation. -/
theorem a_disorder_in_activity_around_a_principle_can_coexist_with_preservation_of_the_principle_itself
    {A : Type}
    (secondary destructive : A)
    (affectsOrder preservesPrinciple mortal : A → Prop)
    (near : affectsOrder secondary ∧ preservesPrinciple secondary)
    (loss : affectsOrder destructive ∧ mortal destructive)
    (incompatibility : ∀ a, mortal a → ¬ preservesPrinciple a) :
    ((affectsOrder secondary ∧ ¬ mortal secondary) ∧ (affectsOrder destructive ∧ mortal destructive)) ∧ ¬ (∀ a, affectsOrder a → mortal a) := by
  have n : ¬ mortal secondary := fun h => incompatibility _ h near.2
  exact ⟨⟨⟨near.1,n⟩,loss⟩,fun all => n (all _ near.1)⟩

/-- I-II.74.9, arg. 3. The objection grants that contempt for divine law is a grave matter and assigns that contempt to each deliberate breach. -/
theorem the_inference_to_contempt_for_every_deliberate_minor_wrong_requires_an_unqualified_identification_of_deliberation_and_contempt
    {A : Type}
    (choice : A)
    (deliberates contempt mortal : A → Prop)
    (considered : deliberates choice)
    (transfer : ∀ a, deliberates a → contempt a)
    (gravity : ∀ a, contempt a → mortal a) :
    mortal choice := gravity _ (transfer _ considered)

/-- I-II.74.9, ad 3. The reply locates contempt in an opposition to the divine law and distinguishes a nonconforming choice which retains its orientation to the end. -/
theorem deliberating_about_an_imperfect_choice_does_not_itself_show_contempt_for_divine_law
    {A : Type}
    (choice : A)
    (deliberates contraryToLaw contempt : A → Prop)
    (caseOfChoice : deliberates choice ∧ ¬ contraryToLaw choice)
    (contemptImpliesContrary : ∀ a, contempt a → contraryToLaw a) :
    (deliberates choice ∧ ¬ contempt choice) ∧ ¬ (∀ a, deliberates a → contempt a) := by
  have n : ¬ contempt choice := fun h => caseOfChoice.2 (contemptImpliesContrary _ h)
  exact ⟨⟨caseOfChoice.1,n⟩,fun all => n (all _ caseOfChoice.1)⟩

/-- I-II.74.9, s. c.. The counterauthority combines attribution of the final consent to higher reason with the possibility of a venial object of choice. -/
theorem consent_to_a_venial_act_supplies_an_instance_of_venial_fault_in_the_higher_rational_office
    {A : Type}
    (choice : A)
    (consents venialObject higher venial : A → Prop)
    (exampleOfChoice : consents choice ∧ venialObject choice)
    (office : ∀ a, consents a → higher a)
    (classification : ∀ a, consents a → venialObject a → venial a) :
    ∃ a, higher a ∧ venial a := ⟨choice,office _ exampleOfChoice.1,classification _ exampleOfChoice.1 exampleOfChoice.2⟩

/-- I-II.74.9, co.. One office contemplates eternal reasons and the other consults them in judging actions. A venial object falls short of the rule without opposing the end that binds the agent to it. -/
theorem higher_reasons_deliberate_consent_can_retain_the_last_end_when_its_object_is_disordered_without_being_contrary_to_that_end
    {A : Type}
    (choice : A)
    (consents retainsEnd mortal higher : A → Prop)
    (eligible : higher choice)
    (decision : consents choice)
    (retained : retainsEnd choice)
    (principle : ∀ a, mortal a → ¬ retainsEnd a) :
    (higher choice ∧ consents choice ∧ ¬ mortal choice) ∧ ¬ (∀ a, higher a → consents a → mortal a) := by
  have r := Aquinas.MoralSinSubject.higher_deliberation_does_not_change_a_venial_object_into_aversion consents retainsEnd mortal choice decision retained principle
  exact ⟨⟨eligible,r⟩,fun all => r.2 (all _ eligible decision)⟩

/-- I-II.74.10, arg. 1. The objection moves from the object proper to higher reason to the completed gravity of every movement about it. -/
theorem a_defect_regarding_the_eternal_object_would_always_be_mortal_if_specific_matter_exhausted_the_conditions_for_actual_mortality
    {A : Type}
    (sudden : A)
    (aboutDivine wrong graveMatter actuallyMortal : A → Prop)
    (caseOfMovement : aboutDivine sudden ∧ wrong sudden)
    (specification : ∀ a, aboutDivine a → wrong a → graveMatter a)
    (purported : ∀ a, graveMatter a → actuallyMortal a) :
    actuallyMortal sudden := purported _ (specification _ caseOfMovement.1 caseOfMovement.2)

/-- I-II.74.10, ad 1. The reply distinguishes the specific matter and the completeness of this token act. The first motion can lack deliberation. -/
theorem grave_matter_and_the_incompleteness_of_a_sudden_movement_can_coincide_without_the_actual_guilt_of_deliberate_refusal
    {A : Type}
    (sudden : A)
    (graveMatter deliberate mortal : A → Prop)
    (grave : graveMatter sudden)
    (incomplete : ¬ deliberate sudden)
    (necessary : ∀ a, mortal a → deliberate a) :
    (graveMatter sudden ∧ ¬ mortal sudden) ∧ ¬ (∀ a, graveMatter a → mortal a) := by
  have r := Aquinas.MoralSinSubject.a_sudden_movement_differs_from_deliberate_incredulity graveMatter deliberate mortal sudden grave incomplete necessary
  exact ⟨r,fun all => r.2 (all _ r.1)⟩

/-- I-II.74.10, arg. 2. The argument presupposes that the power has no simple or sudden apprehension of its proper object. -/
theorem the_objection_makes_every_disordered_act_of_higher_reason_mortal_by_treating_every_act_of_that_faculty_as_deliberation
    {A : Type}
    (movement : A)
    (belongsToReason wrong deliberates mortal : A → Prop)
    (caseOfMovement : belongsToReason movement ∧ wrong movement)
    (purported : ∀ a, belongsToReason a → deliberates a)
    (weight : ∀ a, wrong a → deliberates a → mortal a) :
    mortal movement := weight _ caseOfMovement.2 (purported _ caseOfMovement.1)

/-- I-II.74.10, ad 2. The reply compares practical intuition preceding deliberation with forming propositions before syllogizing. One faculty performs both operations. -/
theorem forming_the_propositions_from_which_reason_argues_is_an_act_of_reason_without_being_that_syllogistic_inference
    {A : Type}
    (apprehension inference : A)
    (reasons syllogizes : A → Prop)
    (initial : reasons apprehension ∧ ¬ syllogizes apprehension)
    (later : reasons inference ∧ syllogizes inference) :
    (reasons apprehension ∧ reasons inference) ∧ ¬ (∀ a, reasons a → syllogizes a) := ⟨⟨initial.1,later.1⟩,fun all => initial.2 (all _ initial.1)⟩

/-- I-II.74.10, arg. 3. The objection treats the highest object as leaving no further measure to which deliberation could appeal. A change of description is not yet allowed. -/
theorem the_absence_of_a_higher_object_would_block_a_higher_consideration_only_if_every_difference_of_consideration_required_two_different_objects
    {R O : Type}
    (first later : R)
    (objectOf : R → O)
    (higher : R → R → Prop)
    (oneObject : objectOf first = objectOf later)
    (assumption : ∀ x y, higher x y → objectOf x ≠ objectOf y) :
    ¬ higher first later := fun h => assumption _ _ h oneObject

/-- I-II.74.10, ad 3. Aquinas distinguishes aspects of the same object. The second consideration is higher in respect of its source without requiring the reasoning person to turn from God to some further thing. -/
theorem the_same_truth_about_god_can_be_considered_as_naturally_knowable_and_as_believed_on_divine_revelation
    {R O : Type}
    (natural revealed : R)
    (god : O)
    (objectOf : R → O)
    (warrantedByRevelation : R → Prop)
    (objects : objectOf natural = god ∧ objectOf revealed = god)
    (warrants : ¬ warrantedByRevelation natural ∧ warrantedByRevelation revealed) :
    (objectOf natural = objectOf revealed ∧ natural ≠ revealed) ∧ ¬ (∀ x y, objectOf x = objectOf y → warrantedByRevelation y → warrantedByRevelation x) := by
  have same := objects.1.trans objects.2.symm
  exact ⟨⟨same,fun e => warrants.1 (e ▸ warrants.2)⟩,fun all => warrants.1 (all _ _ same warrants.2)⟩

/-- I-II.74.10, s. c.. The counterauthority relies on both the attribution to the higher reason considering its object and the venial character of the first movement. -/
theorem the_brief_movement_of_unbelief_is_a_case_in_higher_reason_without_being_an_explicit_deliberate_rejection_of_faith
    {A : Type}
    (movement : A)
    (suddenUnbelief belongsToHigher venial : A → Prop)
    (caseOfUnbelief : suddenUnbelief movement)
    (office : ∀ a, suddenUnbelief a → belongsToHigher a)
    (scope : ∀ a, suddenUnbelief a → venial a) :
    ∃ a, belongsToHigher a ∧ venial a := ⟨movement,office _ caseOfUnbelief,scope _ caseOfUnbelief⟩

/-- I-II.74.10, co.. Aquinas gives the resurrection of the dead as an example. The grave matter is common, but the agent’s apprehension before time for considering the divine law differs from a persisting refusal after deliberation. -/
theorem a_sudden_resistance_to_the_resurrection_viewed_as_beyond_natural_power_and_a_deliberate_refusal_after_considering_revelation_can_concern_the_same_proposition
    {A O : Type}
    (sudden persistent : A)
    (resurrection : O)
    (topic : A → O)
    (deliberate rejectsAsRevealed mortal : A → Prop)
    (same : topic sudden = resurrection ∧ topic persistent = resurrection)
    (before : ¬ deliberate sudden)
    (deliberation : deliberate persistent ∧ rejectsAsRevealed persistent)
    (full : ∀ a, mortal a → deliberate a)
    (rejection : ∀ a, deliberate a → rejectsAsRevealed a → mortal a) :
    (topic sudden = topic persistent ∧ ¬ mortal sudden ∧ mortal persistent) ∧ ¬ (∀ x y, topic x = topic y → mortal y → mortal x) := by
  have equalTopic := same.1.trans same.2.symm
  have n : ¬ mortal sudden := fun h => before (full _ h)
  have y := rejection _ deliberation.1 deliberation.2
  exact ⟨⟨equalTopic,n,y⟩,fun all => n (all _ _ equalTopic y)⟩

end Aquinas.TheMeasureOfDeliberationAndTheRevealedResurrection
