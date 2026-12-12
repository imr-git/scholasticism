import Scholasticism.Aquinas.ASingleComparisonAndTheSeveralObjectsItReaches

namespace Aquinas.Prima

/-- ST I. 85.5, arg. 1 Two terms in one judgment. -/
theorem subject_and_predicate_can_be_reached_together_under_one_relation_without_two_independent_acts_of_attention
    (Act Object : Type)
    (affirmation : Act)
    (subject predicateTerm : Object)
    (compares : Act → Object → Object → Prop)
    (hasTerm : Act → Object → Prop)
    (relationCase : compares affirmation subject predicateTerm)
    (condition : ∀ j x y, compares j x y → hasTerm j x ∧ hasTerm j y)
    (distinctTerms : subject ≠ predicateTerm)
    : (hasTerm affirmation subject ∧ hasTerm affirmation predicateTerm) ∧ (∃ j x y, x ≠ y ∧ hasTerm j x ∧ hasTerm j y) := by
  have h := a_judgment_of_difference_requires_access_to_both_terms_in_the_act_which_compares_them Act Object affirmation subject predicateTerm compares hasTerm relationCase condition distinctTerms
  exact ⟨h.1,⟨affirmation,subject,predicateTerm,distinctTerms,h.1⟩⟩

/-- ST I. 85.5, arg. 2 Abstract consideration and tense. -/
theorem a_tense_distinction_can_change_the_truth_of_a_judgment_while_the_nature_under_which_it_is_made_stays_the_same
    (Time : Type)
    (earlier now : Time)
    (sits : Time → Prop)
    (natureCode : Time → Nat)
    (states : sits earlier ∧ ¬ sits now)
    (common : natureCode earlier = natureCode now)
    : earlier ≠ now ∧ ¬ (∀ s t, natureCode s = natureCode t → (sits s ↔ sits t)) := by
  exact ⟨fun e => states.2 (e ▸ states.1),fun all => states.2 ((all _ _ common).1 states.1)⟩

/-- ST I. 85.5, arg. 3 Identity of bearer and diversity of thought. -/
theorem a_single_bearer_can_satisfy_both_subject_and_predicate_under_distinct_accounts
    (Being : Type)
    (socrates horse : Being)
    (human animal : Being → Prop)
    (person : human socrates)
    (inclusion : ∀ x, human x → animal x)
    (other : animal horse ∧ ¬ human horse)
    : (human socrates ∧ animal socrates) ∧ ¬ (∀ x, human x ↔ animal x) := by
  exact ⟨⟨person,inclusion _ person⟩,fun all => other.2 ((all _).2 other.1)⟩

/-- ST I. 85.5, s. c. Speech as evidence of composition. -/
theorem affirmative_and_negative_speech_supply_two_sorts_of_intellectual_content_when_they_express_the_speakers_judgments
    (Speech Content : Type)
    (yes no : Speech)
    (positive negative : Content)
    (expresses : Speech → Content → Prop)
    (thought : Content → Prop)
    (utterances : expresses yes positive ∧ expresses no negative)
    (signs : ∀ s c, expresses s c → thought c)
    (opposition : positive ≠ negative)
    : (thought positive ∧ thought negative) ∧ (∃ p n, p ≠ n ∧ thought p ∧ thought n) := by
  have p := signs _ _ utterances.1
  have n := signs _ _ utterances.2
  exact ⟨⟨p,n⟩,⟨positive,negative,opposition,p,n⟩⟩

/-- ST I. 85.5, co. From an apprehension to a proposition. -/
theorem a_property_acquired_after_the_initial_grasp_of_an_essence_must_be_related_to_that_subject_to_complete_its_knowledge
    (Content Stage : Type)
    (subject property : Content)
    (early late : Stage)
    (grasps : Stage → Content → Prop)
    (unites completes : Content → Content → Prop)
    (initial : grasps early subject)
    (discovery : grasps late property)
    (comparison : ∀ x y, grasps early x → grasps late y → completes x y → unites x y)
    (completion : completes subject property)
    (lacking : ¬ grasps early property)
    : unites subject property ∧ early ≠ late ∧ (grasps early subject ∧ ¬ grasps early property) := by
  have h := successive_apprehension_requires_judgment_to_join_what_is_learned Content Stage subject property early late grasps unites completes initial discovery comparison completion
  exact ⟨h,fun e => lacking (e.symm ▸ discovery),initial,lacking⟩

/-- ST I. 85.5, co. The comparison with angelic knowledge. -/
theorem knowing_the_content_of_a_composition_does_not_necessarily_mean_reaching_it_by_putting_two_prior_thoughts_together
    (Object Form : Type)
    (thing : Object)
    (properAccount : Form)
    (seesEssence : Object → Form → Prop)
    (determinesComplex : Form → Object → Prop)
    (immediate takesSteps : Object → Prop)
    (apprehension : seesEssence thing properAccount)
    (contents : determinesComplex properAccount thing)
    (intuition : ∀ x f, seesEssence x f → determinesComplex f x → immediate x)
    (mode : ∀ x, immediate x → ¬ takesSteps x)
    : (immediate thing ∧ ¬ takesSteps thing) ∧ ¬ (∀ x f, seesEssence x f → determinesComplex f x → takesSteps x) := by
  have h := simple_intuition_of_complex_truths Object Form thing properAccount seesEssence determinesComplex immediate apprehension contents intuition
  exact ⟨⟨h,mode _ h⟩,fun all => mode _ h (all _ _ apprehension contents)⟩

/-- ST I. 85.5, ad 1 Under one aspect of comparison. -/
theorem affirmation_and_denial_can_assign_opposed_results_to_the_same_comparison_without_increasing_the_number_of_terms
    (Judgment Item : Type)
    (denial : Judgment)
    (subject predicateTerm : Item)
    (compares rejects : Judgment → Item → Item → Prop)
    (attends : Judgment → Item → Prop)
    (negative : rejects denial subject predicateTerm)
    (comparison : ∀ j x y, rejects j x y → compares j x y)
    (terms : ∀ j x y, compares j x y → attends j x ∧ attends j y)
    : (attends denial subject ∧ attends denial predicateTerm) ∧ compares denial subject predicateTerm := by
  have c := comparison _ _ _ negative
  exact ⟨terms _ _ _ c,c⟩

/-- ST I. 85.5, ad 2 Why time returns in judgment. -/
theorem the_reference_to_a_dated_particular_can_qualify_a_judgment_whose_universal_species_was_abstracted
    (Mind Content : Type)
    (learner : Mind)
    (nature : Content)
    (understands particular usesImage abstracted datedJudgment : Mind → Content → Prop)
    (act : understands learner nature)
    (proper : ∀ x f, understands x f → particular x f)
    (access : ∀ x f, particular x f → usesImage x f)
    (history : abstracted learner nature)
    (dating : ∀ x f, usesImage x f → datedJudgment x f)
    : (abstracted learner nature ∧ usesImage learner nature) ∧ datedJudgment learner nature := by
  have h := abstraction_concerning_a_universal_and_an_exercise_of_thought_returning_to_its_particular_can_belong_to_one_act Mind Content learner nature understands particular usesImage abstracted act proper access history
  exact ⟨h.1,dating _ _ h.1.2⟩

/-- ST I. 85.5, ad 3 Predicating the concrete accident. -/
theorem socrates_can_be_the_white_man_without_the_subject_being_numerically_identical_with_whiteness
    (Being : Type)
    (socrates whiteness : Being)
    (human quality : Being → Prop)
    (has : Being → Being → Prop)
    (white : Being → Prop)
    (person : human socrates ∧ ¬ quality socrates)
    (accident : quality whiteness ∧ has socrates whiteness)
    (denomination : ∀ x, has x whiteness → white x)
    : (human socrates ∧ white socrates) ∧ socrates ≠ whiteness ∧ ¬ (∀ x, white x → x = whiteness) := by
  have w := denomination _ accident.2
  have n := fun e : socrates = whiteness => person.2 (e.symm ▸ accident.1)
  exact ⟨⟨person.1,w⟩,n,fun all => n (all _ w)⟩

/-- ST I. 85.5, ad 3 Essential predications of one bearer. -/
theorem animal_rational_human_and_this_human_can_all_be_said_of_socrates_on_distinct_grounds
    (Being : Type)
    (socrates horse : Being)
    (sensitive rational human : Being → Prop)
    (individual : sensitive socrates ∧ rational socrates)
    (definitionLaw : ∀ x, human x ↔ sensitive x ∧ rational x)
    (other : sensitive horse ∧ ¬ rational horse)
    : (sensitive socrates ∧ rational socrates ∧ human socrates) ∧ ¬ (∀ x, sensitive x → human x) ∧ socrates ≠ horse := by
  exact ⟨⟨individual.1,individual.2,(definitionLaw _).2 individual⟩,fun all => other.2 (((definitionLaw _).1 (all _ other.1)).2),fun e => other.2 (e ▸ individual.2)⟩

end Aquinas.Prima
