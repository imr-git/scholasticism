import Scholasticism.Aquinas.SelfLoveTheCommonGoodAndProtectionOfInnocenceDisputed

namespace Aquinas.IntendedEffectsNonretaliationAndDueCareDisputed

/-- II-II.64.7, arg. 1. The objection cites Augustine’s letter to Publicola. Its extension requires that every similar outward outcome involve the intention Augustine rejects. -/
theorem the_objection_from_augustine_identifies_an_intention_with_every_similar_outward_outcome
    {A : Type}
    (sameOutcome choosesHarm underWarning : A → Prop)
    (act : A)
    (outcome : sameOutcome act)
    (identification : ∀ a, sameOutcome a → choosesHarm a)
    (augustine : ∀ a, choosesHarm a → underWarning a) :
    underWarning act := augustine act (identification act outcome)

/-- II-II.64.7, arg. 2. The objection cites De libero arbitrio on goods that can be lost against one’s will and treats bodily life as such a good. -/
theorem the_temporal_good_for_which_an_act_is_chosen_cannot_excuse_an_act_already_classified_as_intrinsically_wrong
    {G : Type}
    (canBeLost temporal justifiesIntrinsicWrong : G → Prop)
    (bodilyLife : G)
    (vulnerability : canBeLost bodilyLife)
    (order : ∀ g, canBeLost g → temporal g)
    (limit : ∀ g, temporal g → ¬ justifiesIntrinsicWrong g) :
    ¬ justifiesIntrinsicWrong bodilyLife := limit bodilyLife (order bodilyLife vulnerability)

/-- II-II.64.7, arg. 3. The objector extends Pope Nicholas’s ruling about clerical status through an assumption concerning the common moral law. -/
theorem extending_a_clerical_disciplinary_ruling_to_all_laypeople_requires_a_universal_moral_ground
    {R : Type}
    (clericalRuling universallyMoral extendsToLaity : R → Prop)
    (citedRule : R)
    (nicholas : clericalRuling citedRule)
    (transfer : ∀ r, clericalRuling r → universallyMoral r)
    (extension : ∀ r, universallyMoral r → extendsToLaity r) :
    extendsToLaity citedRule := extension citedRule (transfer citedRule nicholas)

/-- II-II.64.7, arg. 4. The objection assumes a prior classification of the act and appeals to the priority of spiritual life over bodily life. -/
theorem intending_ones_safety_does_not_excuse_an_act_already_judged_gravely_wrong_under_the_objectors_spiritual_priority
    {A : Type}
    (graveFault chosenForSafety justified : A → Prop)
    (deed : A)
    (moralClass : graveFault deed)
    (safety : chosenForSafety deed)
    (priority : ∀ a, graveFault a → ¬ justified a) :
    chosenForSafety deed ∧ ¬ justified deed := ⟨safety, priority deed moralClass⟩

/-- II-II.64.7, arg. 5. The objection joins a broad reading of Romans 12 to the tree-and-fruit comparison in Matthew 7. The reply limits the Pauline warning to vengeance. -/
theorem the_tree_and_fruit_argument_relies_on_the_scope_assigned_to_pauls_warning_in_romans
    {A : Type}
    (covered badRoot prohibitedFruit : A → Prop)
    (deed : A)
    (scope : covered deed)
    (romans : ∀ a, covered a → badRoot a)
    (matthew : ∀ a, badRoot a → prohibitedFruit a) :
    prohibitedFruit deed := matthew deed (romans deed scope)

/-- II-II.64.7, s. c.. The contrary cites Exodus 22. The inference isolates the distinction between an outcome and its imputation in the cited law. -/
theorem the_historical_exodus_case_challenges_an_inference_from_a_fatal_outcome_alone_to_guilt
    {C : Type}
    (fatalOutcome imputesGuilt : C → Prop)
    (citedCase : C)
    (exodus : fatalOutcome citedCase ∧ ¬ imputesGuilt citedCase) :
    ¬ (∀ c, fatalOutcome c → imputesGuilt c) := fun h => exodus.2 (h citedCase exodus.1)

/-- II-II.64.7, ad 1. Aquinas limits Augustine’s argument to the case of the intended harmful result. His proof distinguishing two effects of one act supplies that distinction. -/
theorem augustines_warning_about_intending_harm_leaves_room_to_distinguish_an_incidental_effect
    {A E : Type}
    (causes intends : A → E → Prop)
    (act : A)
    (intended incidental : E)
    (one : causes act intended)
    (other : causes act incidental)
    (purpose : intends act intended)
    (besideIntention : ¬ intends act incidental) :
    (∃ e, causes act e ∧ intends act e) ∧ (∃ e, causes act e ∧ ¬ intends act e) := Aquinas.JusticeAndLife.two_effects_of_one_act_need_not_share_the_same_intention causes intends act intended incidental one other purpose besideIntention

/-- II-II.64.7, ad 2. Aquinas reads pro his rebus as designating intention and distinguishes it from an effect merely accompanying the act. -/
theorem the_words_for_the_sake_of_mark_an_end_of_choice_in_the_replys_reading_of_augustine
    {A E : Type}
    (chosenFor accompanies : A → E → Prop)
    (deed : A)
    (unintended : E)
    (effect : accompanies deed unintended)
    (intention : ¬ chosenFor deed unintended) :
    ¬ (∀ a e, accompanies a e → chosenFor a e) := fun h => intention (h deed unintended effect)

/-- II-II.64.7, ad 3. Aquinas distinguishes the canonical consequence for status from an attribution of personal culpability. -/
theorem clerical_irregularity_in_the_cited_discipline_does_not_by_itself_establish_personal_fault
    {C : Type}
    (canonicalIrregularity personallyCulpable : C → Prop)
    (citedCase : C)
    (distinction : canonicalIrregularity citedCase ∧ ¬ personallyCulpable citedCase) :
    ¬ (∀ c, canonicalIrregularity c → personallyCulpable c) := fun h => distinction.2 (h citedCase distinction.1)

/-- II-II.64.7, ad 4. Aquinas rejects comparison between a directly chosen wrongful object and a further effect of an act with another object. -/
theorem a_directly_chosen_object_and_an_incidental_effect_differ_under_the_description_of_choice
    {A E : Type}
    (selectedAsObject : A → E → Prop)
    (deed : A)
    (direct incidental : E)
    (choice : selectedAsObject deed direct)
    (beside : ¬ selectedAsObject deed incidental) :
    direct ≠ incidental := fun h => beside (h ▸ choice)

/-- II-II.64.7, ad 5. The reply invokes the gloss on Romans 12 and identifies vindictive retaliation as the target of its warning. -/
theorem pauls_warning_is_read_as_rejecting_retaliation_moved_by_vengeance
    {A : Type}
    (vindictiveReprisal underWarning : A → Prop)
    (deed : A)
    (motive : vindictiveReprisal deed)
    (gloss : ∀ a, vindictiveReprisal a → underWarning a) :
    underWarning deed := gloss deed motive

/-- II-II.64.8, arg. 1. The objection adduces Genesis 4 as interpreted of Lamech. The selected proof tests its move from the cited case to universal guilt. -/
theorem one_accident_attributed_to_lamech_leaves_open_whether_other_unintended_outcomes_involve_negligence
    {A : Type}
    (unintended negligent : A → Prop)
    (lamech otherCase : A)
    (narrative : unintended lamech ∧ negligent lamech)
    (countercase : unintended otherCase ∧ ¬ negligent otherCase) :
    (∃ a, unintended a ∧ negligent a) ∧ ¬ (∀ a, unintended a → negligent a) := ⟨⟨lamech, narrative⟩, fun h => countercase.2 (h otherCase countercase.1)⟩

/-- II-II.64.8, arg. 2. The objection cites Exodus 21 as a counterexample to treating absence of intention toward the consequence as an automatic excuse for the underlying act. -/
theorem a_prior_wrong_and_an_unintended_further_consequence_can_coincide_in_the_exodus_case
    {A : Type}
    (actionWrong unintendedConsequence : A → Prop)
    (deed : A)
    (exodus : actionWrong deed ∧ unintendedConsequence deed) :
    ¬ (∀ a, unintendedConsequence a → ¬ actionWrong a) := fun h => h deed exodus.2 exodus.1

/-- II-II.64.8, arg. 3. The objection gives canonical examples of penalty, then assumes personal fault is necessary for the cited penalty. -/
theorem the_objection_from_penal_canons_needs_a_premise_connecting_the_particular_penalty_and_culpability
    {C : Type}
    (canonicalPenalty culpable : C → Prop)
    (citedCase : C)
    (canons : canonicalPenalty citedCase)
    (proposedGround : ∀ c, canonicalPenalty c → culpable c) :
    culpable citedCase := proposedGround citedCase canons

/-- II-II.64.8, s. c.. The contrary invokes Augustine’s letter to Publicola. The established article-level result gives the consequence under Aquinas’s further qualification of due care. -/
theorem the_unintended_bad_outcome_in_augustines_example_does_not_prove_negligence_where_due_care_was_exercised
    {A : Type}
    (unintended dueCare culpablyNegligent : A → Prop)
    (event : A)
    (accident : unintended event)
    (diligence : dueCare event)
    (negligence : ∀ a, culpablyNegligent a → ¬ dueCare a) :
    unintended event ∧ ¬ culpablyNegligent event := Aquinas.JusticeAndLife.an_unforeseen_outcome_does_not_settle_the_question_of_due_care unintended dueCare culpablyNegligent event accident diligence negligence

/-- II-II.64.8, ad 1. Aquinas’s attribution turns on the added case-specific premise of insufficient care. -/
theorem the_reply_adds_a_failure_of_diligence_to_the_unintended_outcome_in_the_account_of_lamech
    {A : Type}
    (unintended tookDueCare : A → Prop)
    (caseInPoint : A)
    (reading : unintended caseInPoint ∧ ¬ tookDueCare caseInPoint) :
    ¬ (∀ a, unintended a → tookDueCare a) := fun h => reading.2 (h caseInPoint reading.1)

/-- II-II.64.8, ad 2. Aquinas grounds the judgment in the prior wrong and treats foreseeable injury as a further ground. The theorem concerns the persistence of the initial wrong. -/
theorem an_unintended_further_result_does_not_erase_the_underlying_wrong_in_the_exodus_case
    {A : Type}
    (independentlyWrong unintendedFurtherEffect blameless : A → Prop)
    (deed : A)
    (initialWrong : independentlyWrong deed)
    (furtherEffect : unintendedFurtherEffect deed)
    (exclusion : ∀ a, independentlyWrong a → ¬ blameless a) :
    unintendedFurtherEffect deed ∧ ¬ blameless deed := ⟨furtherEffect, exclusion deed initialWrong⟩

structure CircumstancesOfAccident where
  lawfulUndertaking : Bool
  exercisedDueCare : Bool

def canonicalGround (c : CircumstancesOfAccident) : Bool :=
  !c.lawfulUndertaking || !c.exercisedDueCare

/-- II-II.64.8, ad 3. Exclude both grounds precisely when the undertaking was lawful and due care was exercised. -/
theorem the_canons_distinguish_a_wrongful_undertaking_from_a_failure_of_care_within_an_otherwise_lawful_undertaking
    (c : CircumstancesOfAccident) :
    canonicalGround c = false ↔ c.lawfulUndertaking = true ∧ c.exercisedDueCare = true := by
  obtain ⟨lawful, careful⟩ := c
  cases lawful <;> cases careful <;> decide

end Aquinas.IntendedEffectsNonretaliationAndDueCareDisputed
