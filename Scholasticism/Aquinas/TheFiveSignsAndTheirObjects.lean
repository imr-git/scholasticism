import Scholasticism.Aquinas.FreedomOfChoiceAndTheScopeOfImpeccability

namespace Aquinas.Prima

/-- ST I. 19.11, arg. 1 Knowledge and its signs. -/
theorem a_parallel_between_will_and_knowledge_excludes_signs_only_if_their_roles_in_effecting_works_are_identical
    (Kind : Type)
    (knowledge will : Kind)
    (personallyNamedBySigns : Kind → Prop)
    (parallel : personallyNamedBySigns will → personallyNamedBySigns knowledge)
    (usage : ¬ personallyNamedBySigns knowledge)
    : ¬ personallyNamedBySigns will := fun h => usage (parallel h)

/-- ST I. 19.11, arg. 2 Would every sign be false or unnecessary?. -/
theorem the_dilemma_from_falsity_and_superfluity_depends_on_an_exhaustive_account_of_what_a_sign_does
    (Kind : Type)
    (candidate : Kind)
    (agrees falseSign redundant admissible : Kind → Prop)
    (agreement : agrees candidate ∨ ¬ agrees candidate)
    (identical : ∀ x, agrees x → redundant x)
    (difference : ∀ x, ¬ agrees x → falseSign x)
    (excludes : ∀ x, falseSign x ∨ redundant x → ¬ admissible x)
    : ¬ admissible candidate := agreement.elim (fun h => excludes _ (Or.inr (identical _ h))) (fun h => excludes _ (Or.inl (difference _ h)))

/-- ST I. 19.11, s. c. Which psalter supplies the plural?. -/
theorem the_plural_in_the_greek_and_latin_psalter_cannot_count_distinct_divine_volitions_if_the_will_is_one
    (Kind : Type)
    (x y : Kind)
    (calledWill essentialWill : Kind → Prop)
    (plural : calledWill x ∧ calledWill y ∧ x ≠ y)
    (one : ∀ a b, essentialWill a → essentialWill b → a = b)
    : ¬ (∀ a, calledWill a → essentialWill a) := fun h => plural.2.2 (one _ _ (h _ plural.1) (h _ plural.2.1))

/-- ST I. 19.11, co. Calling a command God’s will. -/
theorem a_divine_command_can_receive_the_name_of_will_by_customary_signification
    (Person Kind : Type)
    (command : Person)
    (volition : Kind)
    (signs discloses calledByName : Person → Kind → Prop)
    (directive : discloses command volition)
    (signification : ∀ x f, discloses x f → signs x f)
    (figure : ∀ x f, signs x f → calledByName x f)
    : signs command volition ∧ calledByName command volition := signs_receive_the_name_of_the_act Person Kind command volition signs discloses calledByName directive signification figure

/-- ST I. 19.11, co. The sign and the good pleasure. -/
theorem lombards_distinction_between_a_temporal_sign_and_the_eternal_good_pleasure_explains_how_the_sign_can_take_its_name
    (Kind : Type)
    (command goodPleasure : Kind)
    (eternal : Kind → Prop)
    (signifies : Kind → Kind → Prop)
    (reference : signifies command goodPleasure)
    (temporal : ¬ eternal command)
    (lasting : eternal goodPleasure)
    : signifies command goodPleasure ∧ command ≠ goodPleasure := Lombard.a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct command goodPleasure eternal signifies reference temporal lasting

/-- ST I. 19.11, ad 1 Why there is no parallel for knowledge. -/
theorem knowledge_of_an_unexecuted_work_exposes_the_asymmetry_between_cognition_and_effective_willing
    (Kind : Type)
    (project : Kind)
    (known willed made : Kind → Prop)
    (intellect : known project)
    (unexecuted : ¬ made project)
    (efficacy : ∀ x, willed x → made x)
    : known project ∧ ¬ willed project ∧ ¬ (∀ x, known x → willed x) := ⟨intellect,fun h => unexecuted (efficacy _ h),fun h => unexecuted (efficacy _ (h _ intellect))⟩

/-- ST I. 19.11, ad 2 Punishment as an effect ordinarily associated with anger. -/
theorem calling_a_punishment_anger_does_not_entail_a_divine_passion
    (Kind : Type)
    (punishment : Kind)
    (calledAnger literalAnger involvesPassion : Kind → Prop)
    (language : calledAnger punishment)
    (proper : ∀ x, literalAnger x → involvesPassion x)
    (impassible : ¬ involvesPassion punishment)
    : calledAnger punishment ∧ ¬ literalAnger punishment := ⟨language,fun h => impassible (proper _ h)⟩

/-- ST I. 19.12, arg. 1 Can the same thing have more than one sign?. -/
theorem overlap_between_a_command_and_an_operation_refutes_disjointness_of_the_underlying_objects
    (Kind : Type)
    (good fault : Kind)
    (commanded effected prohibited permitted : Kind → Prop)
    (practice : commanded good ∧ effected good)
    (offense : prohibited fault ∧ permitted fault)
    : ¬ (∀ x, commanded x → ¬ effected x) ∧ ¬ (∀ x, prohibited x → ¬ permitted x) := ⟨fun h => h _ practice.1 practice.2,fun h => h _ offense.1 offense.2⟩

/-- ST I. 19.12, arg. 2 The overlap with good pleasure. -/
theorem effective_operation_excludes_signification_only_if_proper_and_figurative_ascription_have_disjoint_objects
    (Kind : Type)
    (effect : Kind)
    (operated effectivelyWilled manifested : Kind → Prop)
    (actual : operated effect)
    (wisdom : ∀ x, operated x → effectivelyWilled x)
    (disjoint : ∀ x, effectivelyWilled x → ¬ manifested x)
    : ¬ manifested effect := disjoint _ (wisdom _ actual)

/-- ST I. 19.12, arg. 3 Different recipients. -/
theorem the_narrower_range_of_a_precept_would_preclude_a_common_classification_only_under_a_uniform_domain_rule
    (Kind : Type)
    (plant : Kind)
    (operatedOn commanded rational : Kind → Prop)
    (plantCase : operatedOn plant ∧ ¬ rational plant)
    (address : ∀ x, commanded x → rational x)
    : ¬ (∀ x, operatedOn x → commanded x) := fun h => plantCase.2 (address _ (h _ plantCase.1))

/-- ST I. 19.12, arg. 4 One way to hit and many ways to miss. -/
theorem many_ways_of_missing_the_good_do_not_by_themselves_count_modes_of_moral_direction
    (Kind : Type)
    (firstFault secondFault : Kind)
    (directiveFor : Kind → Kind)
    (different : firstFault ≠ secondFault)
    (sameProhibition : directiveFor firstFault = directiveFor secondFault)
    : ¬ (∀ x y, directiveFor x = directiveFor y → x = y) := fun h => different (h _ _ sameProhibition)

/-- ST I. 19.12, co. A classification by how an intention is manifested. -/
theorem the_two_ways_of_manifesting_will_branch_into_operation_permission_precept_prohibition_and_counsel
    (Kind : Type)
    (sign own addressed direct indirect binding persuasive positive negative : Kind → Prop)
    (division : ∀ x, sign x → own x ∨ addressed x)
    (conduct : ∀ x, own x → direct x ∨ indirect x)
    (instruction : ∀ x, addressed x → binding x ∨ persuasive x)
    (obligation : ∀ x, binding x → positive x ∨ negative x)
    : ∀ x, sign x → direct x ∨ indirect x ∨ positive x ∨ negative x ∨ persuasive x := five_signs_from_modes_of_manifestation Kind sign own addressed direct indirect binding persuasive positive negative division conduct instruction obligation

/-- ST I. 19.12, co. A second arrangement by time and object. -/
theorem the_second_arrangement_distinguishes_present_operation_or_permission_from_future_directives
    (Kind : Type)
    (presentGood presentFault futureFault necessaryGood furtherGood : Kind)
    (operation permission prohibition command counsel : Kind → Prop)
    (present future good required : Kind → Prop)
    (examplesOfKinds : (present presentGood ∧ good presentGood) ∧ (present presentFault ∧ ¬ good presentFault) ∧ (future futureFault ∧ ¬ good futureFault) ∧ (future necessaryGood ∧ good necessaryGood ∧ required necessaryGood) ∧ (future furtherGood ∧ good furtherGood ∧ ¬ required furtherGood))
    (observed : ∀ x, present x → (good x → operation x) ∧ (¬ good x → permission x))
    (directed : ∀ x, future x → (¬ good x → prohibition x) ∧ (good x → required x → command x) ∧ (good x → ¬ required x → counsel x))
    : operation presentGood ∧ permission presentFault ∧ prohibition futureFault ∧ command necessaryGood ∧ counsel furtherGood := by
  obtain ⟨a,b,c,d,e⟩ := examplesOfKinds
  exact ⟨(observed _ a.1).1 a.2,(observed _ b.1).2 b.2,(directed _ c.1).1 c.2,(directed _ d.1).2.1 d.2.1 d.2.2,(directed _ e.1).2.2 e.2.1 e.2.2⟩

/-- ST I. 19.12, ad 1 Many signs for one thing. -/
theorem one_event_can_receive_a_command_and_an_operation_from_different_modes_of_declaration
    (Kind : Type)
    (command operation : Kind)
    (target : Kind → Kind)
    (different : command ≠ operation)
    (sameObject : target command = target operation)
    : ¬ (∀ x y, target x = target y → x = y) := fun h => different (h _ _ sameObject)

/-- ST I. 19.12, ad 2 Operation and the person addressed. -/
theorem a_divine_operation_can_be_both_a_sign_and_the_object_of_effective_willing_while_a_directive_can_be_unfulfilled
    (Kind : Type)
    (completed commanded : Kind)
    (operated directive sign effective : Kind → Prop)
    (facts : operated completed ∧ directive commanded ∧ ¬ effective commanded)
    (ownAct : ∀ x, operated x → sign x ∧ effective x)
    (direction : ∀ x, directive x → sign x)
    : (∃ x, sign x ∧ effective x) ∧ (∃ x, sign x ∧ ¬ effective x) := ⟨⟨completed,ownAct _ facts.1⟩,⟨commanded,direction _ facts.2.1,facts.2.2⟩⟩

/-- ST I. 19.12, ad 3 Why there are three additional signs for rational creatures. -/
theorem a_rational_agents_mastery_of_its_own_acts_explains_the_additional_modes_of_direction
    (Kind : Type)
    (plant : Kind)
    (required forbidden counseled selfDirecting : Kind → Prop)
    (address : ∀ x, required x ∨ forbidden x ∨ counseled x → selfDirecting x)
    (nonrational : ¬ selfDirecting plant)
    : ¬ required plant ∧ ¬ forbidden plant ∧ ¬ counseled plant := ⟨fun h => nonrational (address _ (Or.inl h)),fun h => nonrational (address _ (Or.inr (Or.inl h))),fun h => nonrational (address _ (Or.inr (Or.inr h)))⟩

/-- ST I. 19.12, ad 4 Two relations to the final good. -/
theorem the_distinction_between_necessary_and_additional_goods_explains_command_and_counsel
    (Kind : Type)
    (needed better smallHarm : Kind)
    (neededForFruition improvesAttainment lesserHarm command counselToSeek counselToAvoid : Kind → Prop)
    (objects : neededForFruition needed ∧ improvesAttainment better ∧ lesserHarm smallHarm)
    (indispensable : ∀ x, neededForFruition x → command x)
    (excellence : ∀ x, improvesAttainment x → counselToSeek x)
    (alternative : ∀ x, lesserHarm x → counselToAvoid x)
    : command needed ∧ counselToSeek better ∧ counselToAvoid smallHarm := ⟨indispensable _ objects.1,excellence _ objects.2.1,alternative _ objects.2.2⟩

end Aquinas.Prima
