import Scholasticism.Aquinas.TheUndividedLineThePointAndTheUnitOfNumber

namespace Aquinas.Prima

/-- ST I. 86.1, arg. 1 The subject of the proposition. -/
theorem judging_that_socrates_is_human_requires_access_to_both_terms_without_determining_the_mode_of_access
    (Term : Type)
    (socrates human : Term)
    (judges : Term → Term → Prop)
    (known direct : Term → Prop)
    (affirmation : judges socrates human)
    (terms : ∀ s p, judges s p → known s ∧ known p)
    (imageRoute : ¬ direct socrates)
    : (known socrates ∧ known human) ∧ ¬ (∀ s p, judges s p → direct s) := by
  exact ⟨terms _ _ affirmation,fun all => imageRoute (all _ _ affirmation)⟩

/-- ST I. 86.1, arg. 2 A deed done here. -/
theorem directing_a_deed_requires_some_apprehension_of_its_individual_object
    (Deed Object : Type)
    (aid : Deed)
    (recipient : Object)
    (directs : Deed → Prop)
    (concerns : Deed → Object → Prop)
    (apprehends singular : Object → Prop)
    (particular : directs aid ∧ concerns aid recipient ∧ singular recipient)
    (guidance : ∀ d x, directs d → concerns d x → apprehends x)
    : (∃ x, singular x ∧ apprehends x) ∧ ¬ (∀ x, singular x → ¬ apprehends x) := by
  have h := guidance _ _ particular.1 particular.2.1
  exact ⟨⟨recipient,particular.2.2,h⟩,fun all => all _ particular.2.2 h⟩

/-- ST I. 86.1, arg. 3 The thinker as individual. -/
theorem an_individual_intellect_which_knows_itself_supplies_a_singular_object_of_knowledge
    (Subject Act : Type)
    (mind : Subject)
    (reflection : Act)
    (exercises : Subject → Act → Prop)
    (apprehends : Subject → Subject → Prop)
    (individual : Subject → Prop)
    (exercise : exercises mind reflection)
    (agency : ∀ x t, exercises x t → individual x)
    (reflexiveCase : apprehends mind mind)
    : (∃ x, individual x ∧ apprehends mind x) ∧ ¬ (∀ x, individual x → ¬ apprehends mind x) := by
  have h := agency _ _ exercise
  exact ⟨⟨mind,h,reflexiveCase⟩,fun all => all _ h reflexiveCase⟩

/-- ST I. 86.1, arg. 4 The stronger reading of the rule of superiority. -/
theorem a_transfer_of_every_sensory_power_in_its_same_mode_would_give_direct_intellectual_knowledge_of_this_individual
    (Object Mode : Type)
    (thing : Object)
    (concrete abstracted : Mode)
    (sense intellect : Object → Mode → Prop)
    (encounter : sense thing concrete)
    (higher : intellect thing abstracted ∧ ¬ intellect thing concrete)
    : ((∀ x m, sense x m → intellect x m) → intellect thing concrete) ∧ (∃ m, intellect thing m) ∧ ¬ (∀ x m, sense x m → intellect x m) := by
  exact ⟨fun all => all _ _ encounter,⟨abstracted,higher.1⟩,fun all => higher.2 (all _ _ encounter)⟩

/-- ST I. 86.1, s. c. Aristotle on contrary physical principles. -/
theorem explaining_dense_and_rare_through_a_more_general_contrariety_reverses_the_perceptual_order
    (Pair : Type)
    (generalPair denseRare : Pair)
    (clearerToReason clearerToSense : Pair → Pair → Prop)
    (rational : clearerToReason generalPair denseRare)
    (sensory : clearerToSense denseRare generalPair)
    (orderLaw : ∀ x y, clearerToSense x y → ¬ clearerToSense y x)
    : (clearerToReason generalPair denseRare ∧ ¬ clearerToSense generalPair denseRare) ∧ ¬ (∀ x y, clearerToReason x y → clearerToSense x y) := by
  have h := orderLaw _ _ sensory
  exact ⟨⟨rational,h⟩,fun all => h (all _ _ rational)⟩

/-- ST I. 86.1, co. Socrates and another human. -/
theorem abstraction_preserves_the_nature_shared_by_socrates_and_plato_while_the_image_supplies_a_distinct_singular_reference
    (Subject Image Form : Type)
    (socrates plato : Subject)
    (human : Form)
    (image : Image)
    (nature : Subject → Form)
    (depicts : Image → Subject → Prop)
    (consulted : Image → Prop)
    (indirect directUniversal individual : Subject → Prop)
    (shared : nature socrates = human ∧ nature plato = human)
    (two : socrates ≠ plato)
    (picture : depicts image socrates)
    (reflection : consulted image)
    (route : ∀ i x, consulted i → depicts i x → indirect x)
    (singularCase : individual socrates)
    (abstraction : ∀ x, individual x → ¬ directUniversal x)
    : (indirect socrates ∧ ¬ directUniversal socrates) ∧ (nature socrates = human ∧ ¬ (∀ x, nature x = human → x = socrates)) := by
  have h := indirect_singular_knowledge_through_a_return_to_the_image Subject Image socrates image depicts consulted indirect directUniversal individual picture reflection route singularCase abstraction
  exact ⟨h,shared.1,fun all => two (all _ shared.2).symm⟩

/-- ST I. 86.1, ad 2 The practical syllogism and its minor. -/
theorem the_sweet_thing_actually_tasted_requires_a_singular_practical_minor_and_an_unimpeded_agent
    (Food : Type)
    (morsel : Food)
    (sweet oughtToTaste tastes : Food → Prop)
    (canAct unimpeded : Prop)
    (major : ∀ x, sweet x → oughtToTaste x)
    (minor : sweet morsel)
    (execution : ∀ x, oughtToTaste x → canAct → unimpeded → tastes x)
    (opportunity : canAct ∧ unimpeded)
    : (oughtToTaste morsel ∧ tastes morsel) ∧ ¬ (∀ p q : Food → Prop, (∀ x, p x → q x) → q morsel) := by
  have duty := major _ minor
  exact ⟨⟨duty,execution _ duty opportunity.1 opportunity.2⟩,fun all => all (fun _ => False) (fun _ => False) (fun _ h => h)⟩

/-- ST I. 86.1, ad 3 What accounts for the exclusion. -/
theorem the_intelligibility_of_this_immaterial_intellect_disproves_an_exclusion_of_all_singulars
    (Object : Type)
    (mind : Object)
    (singular material directlyIntelligible : Object → Prop)
    (selfCase : singular mind ∧ directlyIntelligible mind)
    (limitCase : ∀ x, singular x → material x → ¬ directlyIntelligible x)
    : ¬ material mind ∧ ¬ (∀ x, singular x → ¬ directlyIntelligible x) := by
  exact ⟨fun h => limitCase _ selfCase.1 h selfCase.2,fun all => all _ selfCase.1 selfCase.2⟩

/-- ST I. 86.1, ad 4 Two ways of reaching what is presented. -/
theorem two_distinct_individuals_can_be_sensed_separately_and_understood_under_the_same_abstract_account
    (Object Form : Type)
    (first second : Object)
    (sensed : Object → Prop)
    (account : Object → Form)
    (two : first ≠ second)
    (casesSeen : sensed first ∧ sensed second)
    (common : account first = account second)
    : (∃ x y, sensed x ∧ sensed y ∧ x ≠ y ∧ account x = account y) ∧ ¬ (∀ x y, account x = account y → x = y) := by
  exact ⟨⟨first,second,casesSeen.1,casesSeen.2,two,common⟩,fun all => two (all _ _ common)⟩

end Aquinas.Prima
