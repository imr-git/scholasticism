import Scholasticism.Aquinas.TheConstitutionOfTheSoulAndTheFormByWhichItKnowsABody

namespace Aquinas.Prima

/-- ST I. 84.3, arg. 1 Gregory’s comparison and the Book of Causes. -/
theorem sharing_the_act_of_understanding_does_not_transfer_the_angels_initial_possession_of_a_given_form_to_the_human_learner
    (Knower Form : Type)
    (angel learner : Knower)
    (figure : Form)
    (intellectual : Knower → Prop)
    (initiallyHas laterHas : Knower → Form → Prop)
    (shared : intellectual angel ∧ intellectual learner)
    (fullness : initiallyHas angel figure)
    (acquisition : ¬ initiallyHas learner figure ∧ laterHas learner figure)
    : (intellectual learner ∧ laterHas learner figure) ∧ angel ≠ learner ∧ ¬ (∀ x, intellectual x → initiallyHas x figure) := by
  exact ⟨⟨shared.2,acquisition.2⟩,fun e => acquisition.1 (e ▸ fullness),fun all => acquisition.1 (all _ shared.2)⟩

/-- ST I. 84.3, arg. 2 The comparison with prime matter. -/
theorem initial_possession_of_some_form_does_not_imply_initial_possession_of_every_form_to_which_a_subject_is_in_potency
    (Form : Type)
    (present later : Form)
    (inPotency actual : Form → Prop)
    (formed : actual present)
    (other : inPotency later ∧ ¬ actual later)
    : (∃ f, actual f) ∧ present ≠ later ∧ ¬ (∀ f, inPotency f → actual f) := by
  exact ⟨⟨present,formed⟩,fun e => other.2 (e ▸ formed),fun all => other.2 (all _ other.1)⟩

/-- ST I. 84.3, arg. 3 The square in Plato’s Meno. -/
theorem double_the_side_and_three_feet_both_fail_to_double_the_area_while_four_half_squares_give_eight
    (originalSide twiceSide trialSide halfArea : Nat)
    (diagram : originalSide = 2 ∧ twiceSide = 4 ∧ trialSide = 3 ∧ halfArea = 2)
    : (twiceSide * twiceSide ≠ 2 * (originalSide * originalSide) ∧ trialSide * trialSide ≠ 2 * (originalSide * originalSide)) ∧ (4 * halfArea = 2 * (originalSide * originalSide) ∧ 4 * halfArea = 8) := by
  rcases diagram with ⟨rfl,rfl,rfl,rfl⟩
  decide

/-- ST I. 84.3, arg. 3 The boy’s epistemic status. -/
theorem a_true_response_after_questioning_neither_entails_prior_knowledge_nor_settles_platos_account_of_true_opinion
    (Stage : Type)
    (first corrected : Stage)
    (correct settled : Stage → Prop)
    (initial : ¬ correct first)
    (later : correct corrected ∧ ¬ settled corrected)
    (knowledge : ∀ s, settled s → correct s)
    : (¬ settled first ∧ correct corrected) ∧ first ≠ corrected ∧ ¬ (∀ s, correct s → settled s) := by
  exact ⟨⟨fun h => initial (knowledge _ h),later.1⟩,fun e => initial (e.symm ▸ later.1),fun all => later.2 (all _ later.1)⟩

/-- ST I. 84.3, s. c. The tablet of On the Soul III.4. -/
theorem a_tablet_open_to_two_different_inscriptions_need_not_bear_either_of_them_at_the_start
    (Mark : Type)
    (first second : Mark)
    (possible written : Mark → Prop)
    (capacity : possible first ∧ possible second)
    (alternatives : first ≠ second)
    (blank : ∀ m, ¬ written m)
    : (∃ x y, possible x ∧ possible y ∧ x ≠ y) ∧ ¬ (∃ x, written x) ∧ ¬ (∀ x, possible x → written x) := by
  exact ⟨⟨first,second,capacity.1,capacity.2,alternatives⟩,fun ⟨x,h⟩ => blank _ h,fun all => blank _ (all _ capacity.1)⟩

/-- ST I. 84.3, co. How the Platonist answers the argument from potentiality. -/
theorem lack_of_current_operation_entails_lack_of_the_actual_form_only_if_the_relevant_obstruction_is_excluded
    (Case : Type)
    (blocked clear : Case)
    (form impeded acts : Case → Prop)
    (obstruction : form blocked ∧ impeded blocked ∧ ¬ acts blocked)
    (freePath : ¬ impeded clear ∧ ¬ acts clear)
    (operation : ∀ x, form x → ¬ impeded x → acts x)
    : (form blocked ∧ ¬ acts blocked) ∧ ¬ form clear ∧ ¬ (∀ x, ¬ acts x → ¬ form x) := by
  exact ⟨⟨obstruction.1,obstruction.2.2⟩,fun h => freePath.2 (operation _ h freePath.1),fun all => all _ obstruction.2.2 obstruction.1⟩

/-- ST I. 84.3, co. The test from forgotten knowledge. -/
theorem a_completely_forgotten_claim_fails_the_proposed_test_for_what_is_naturally_known_as_a_first_principle
    (Claim : Type)
    (principle conclusion : Claim)
    (naturalKnowledge recognizes : Claim → Prop)
    (axiomCase : naturalKnowledge principle)
    (retention : ∀ x, naturalKnowledge x → recognizes x)
    (unlearned : ¬ recognizes conclusion)
    : (recognizes principle ∧ ¬ naturalKnowledge conclusion) ∧ principle ≠ conclusion ∧ ¬ (∀ x, naturalKnowledge x) := by
  have n := fun h => unlearned (retention _ h)
  exact ⟨⟨retention _ axiomCase,n⟩,fun e => n (e ▸ axiomCase),fun all => n (all _)⟩

/-- ST I. 84.3, co. The test from natural bodily union. -/
theorem a_natural_union_wholly_preventing_every_operation_native_to_a_power_would_violate_the_teleological_premise_of_the_objection
    (Act : Type)
    (native operative embodied : Act → Prop)
    (embodiment : ∀ a, operative a → embodied a)
    (fitness : ∃ a, native a ∧ operative a)
    : (∃ a, native a ∧ embodied a ∧ operative a) ∧ ¬ (∀ a, native a → embodied a → ¬ operative a) := by
  obtain ⟨a,n,o⟩ := fitness
  exact ⟨⟨a,n,embodiment _ o,o⟩,fun all => all _ n (embodiment _ o) o⟩

/-- ST I. 84.3, co. The test from the missing sense. -/
theorem the_lack_of_perceptual_acquaintance_with_colour_excludes_an_innate_store_only_given_a_premise_about_availability
    (Learner Content : Type)
    (learner : Learner)
    (colour : Content)
    (innate acquainted : Learner → Content → Prop)
    (store : Prop)
    (stock : store → (∀ p x, innate p x))
    (access : ∀ p x, innate p x → acquainted p x)
    (missing : ¬ acquainted learner colour)
    : ¬ store ∧ ¬ innate learner colour := by
  have n := the_missing_sense_tests_the_innate_species_account Learner Content learner colour innate acquainted store stock access missing
  exact ⟨n,fun h => missing (access _ _ h)⟩

/-- ST I. 84.3, ad 1 The human and angelic modes. -/
theorem sharing_intellectual_activity_leaves_open_whether_the_initial_mode_is_direct_or_reached_by_learning
    (Person Kind : Type)
    (angel soul : Person)
    (species mode : Person → Kind)
    (direct discursive : Kind)
    (canIntuit : Person → Prop)
    (angels : mode angel = direct)
    (souls : mode soul = discursive ∧ canIntuit soul)
    (difference : direct ≠ discursive)
    (stable : ∀ x y, species x = species y → mode x = mode y)
    : (species angel ≠ species soul ∧ canIntuit soul) ∧ ¬ (∀ x, canIntuit x → mode x = direct) := by
  have h := discursive_understanding_and_simple_intuition_can_share_a_source_in_wisdom_while_distinguishing_the_natural_modes_of_angel_and_soul Person Kind angel soul species mode direct discursive canIntuit angels souls difference stable
  exact ⟨⟨h.1.1,h.2⟩,fun all => difference ((all _ h.2).symm.trans souls.1)⟩

/-- ST I. 84.3, ad 2 The use of form in two orders. -/
theorem the_substantial_form_required_to_exist_does_not_make_every_intelligible_form_necessary_for_the_existence_of_an_intellect
    (Subject Form : Type)
    (material learner : Subject)
    (first lesson : Form)
    (existsAsSubject : Subject → Prop)
    (substantial intelligible : Subject → Form → Prop)
    (matter : existsAsSubject material ∧ substantial material first)
    (learnerCase : existsAsSubject learner ∧ ¬ intelligible learner lesson)
    (need : ∀ x, x = material → existsAsSubject x → (∃ f, substantial x f))
    : (∃ f, substantial material f) ∧ (existsAsSubject learner ∧ ¬ intelligible learner lesson) ∧ ¬ (∀ x, existsAsSubject x → (∀ f, intelligible x f)) := by
  exact ⟨need _ rfl matter.1,learnerCase,fun all => learnerCase.2 (all _ learnerCase.1 _)⟩

/-- ST I. 84.3, ad 3 What ordered questions can teach. -/
theorem a_demonstration_disclosed_in_order_can_yield_a_correct_later_answer_without_prior_possession_of_its_conclusion
    (Stage : Type)
    (initial asked told : Stage)
    (graspsPrinciple understandsLink knowsConclusion : Stage → Prop)
    (beginning : graspsPrinciple initial ∧ ¬ knowsConclusion initial)
    (question : graspsPrinciple asked ∧ understandsLink asked)
    (statement : graspsPrinciple told ∧ understandsLink told)
    (inference : ∀ s, graspsPrinciple s → understandsLink s → knowsConclusion s)
    : (knowsConclusion asked ∧ knowsConclusion told) ∧ ¬ knowsConclusion initial ∧ ¬ (∀ s, graspsPrinciple s → knowsConclusion s) := by
  exact ⟨⟨inference _ question.1 question.2,inference _ statement.1 statement.2⟩,beginning.2,fun all => beginning.2 (all _ beginning.1)⟩

end Aquinas.Prima
