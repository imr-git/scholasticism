import Scholasticism.Aquinas.TheColourOfAnAppleAndThreeDegreesOfAbstraction

namespace Aquinas.Prima

/-- ST I. 85.2, arg. 1 What is in the act of understanding. -/
theorem the_presence_of_a_likeness_in_the_knower_does_not_put_the_bodily_thing_it_presents_inside_the_knower
    (Thing : Type)
    (stone likeness : Thing)
    (internal known : Thing → Prop)
    (represents : Thing → Thing → Prop)
    (reception : internal likeness ∧ ¬ internal stone)
    (relationCase : represents likeness stone)
    (access : ∀ r x, internal r → represents r x → known x)
    : (known stone ∧ ¬ internal stone) ∧ likeness ≠ stone ∧ ¬ (∀ x, known x → internal x) := by
  have h := access _ _ reception.1 relationCase
  exact ⟨⟨h,reception.2⟩,fun e => reception.2 (e ▸ reception.1),fun all => reception.2 (all _ h)⟩

/-- ST I. 85.2, arg. 2 Where the actual intelligible exists. -/
theorem the_nature_in_an_individual_and_its_mode_of_being_thought_can_have_different_bearers
    (Bearer : Type)
    (person mind : Bearer)
    (instantiates presentsUniversally : Bearer → Prop)
    (external : instantiates person ∧ ¬ presentsUniversally person)
    (intellectual : presentsUniversally mind)
    : person ≠ mind ∧ ¬ (∀ x, instantiates x → presentsUniversally x) := by
  exact ⟨fun e => external.2 (e.symm ▸ intellectual),fun all => external.2 (all _ external.1)⟩

/-- ST I. 85.2, arg. 3 Aristotle’s affections of the soul. -/
theorem signifying_an_achievement_of_thought_does_not_make_the_initial_received_species_the_thing_a_word_signifies
    (Item : Type)
    (name received definitionTerm : Item)
    (signifies : Item → Item → Prop)
    (signified : signifies name definitionTerm)
    (uniqueSense : ∀ x y, signifies name x → signifies name y → x = y)
    (distinctItems : definitionTerm ≠ received)
    : ¬ signifies name received ∧ (∃ x, signifies name x ∧ x ≠ received) := by
  exact ⟨fun h => distinctItems (uniqueSense _ _ signified h),⟨definitionTerm,signified,distinctItems⟩⟩

/-- ST I. 85.2, s. c. The sensible species and the thing seen. -/
theorem seeing_an_external_object_by_a_sensible_likeness_distinguishes_the_roles_used_in_the_intellectual_analogy
    (Item : Type)
    (apple image : Item)
    (isSeen byWhich : Item → Prop)
    (objectCase : isSeen apple ∧ ¬ byWhich apple)
    (meansCase : byWhich image)
    : apple ≠ image ∧ ¬ (∀ x, isSeen x → byWhich x) := by
  exact ⟨fun e => objectCase.2 (e.symm ▸ meansCase),fun all => objectCase.2 (all _ objectCase.1)⟩

/-- ST I. 85.2, co. A consequence for natural science. -/
theorem natural_science_of_a_real_stone_refutes_the_thesis_that_every_primary_scientific_object_is_a_species_in_the_mind
    (Thing : Type)
    (stone : Thing)
    (scientific grasped internal : Thing → Prop)
    (objectCase : scientific stone)
    (domain : ∀ x, scientific x → grasped x)
    (exterior : ¬ internal stone)
    : ¬ (∀ x, grasped x → internal x) ∧ (∃ x, scientific x ∧ grasped x ∧ ¬ internal x) := by
  have h := external_subject_matter_excludes_science_of_images_alone Thing stone scientific grasped internal objectCase domain exterior
  exact ⟨h,⟨stone,objectCase,domain _ objectCase,exterior⟩⟩

/-- ST I. 85.2, co. The healthy and the impaired palate. -/
theorem two_true_reports_of_opposite_taste_appearances_do_not_make_opposite_unqualified_judgments_about_the_same_honey_both_true
    (Taster Food : Type)
    (healthy impaired : Taster)
    (honey : Food)
    (seemsSweet seemsBitter : Taster → Food → Prop)
    (sweet bitter : Food → Prop)
    (reports : seemsSweet healthy honey ∧ seemsBitter impaired honey)
    (incompatible : ∀ f, bitter f → ¬ sweet f)
    : (seemsSweet healthy honey ∧ seemsBitter impaired honey) ∧ ¬ ((∀ t f, seemsSweet t f → sweet f) ∧ (∀ t f, seemsBitter t f → bitter f)) := by
  refine ⟨reports,?_⟩
  rintro ⟨s,b⟩
  exact incompatible _ (b _ _ reports.2) (s _ _ reports.1)

/-- ST I. 85.2, co. The term and the form of the operation. -/
theorem an_action_remaining_in_the_knower_can_be_directed_to_an_external_thing_by_a_form_received_in_the_knower
    (Operation Subject : Type)
    (vision heating : Operation)
    (seer stone : Subject)
    (endsIn directedAt : Operation → Subject → Prop)
    (seeing : endsIn vision seer ∧ directedAt vision stone)
    (outward : endsIn heating stone)
    (uniqueTerm : ∀ a x y, endsIn a x → endsIn a y → x = y)
    (distinctSubjects : seer ≠ stone)
    : ¬ endsIn vision stone ∧ vision ≠ heating ∧ ¬ (∀ a x, directedAt a x → endsIn a x) := by
  have n := fun h => distinctSubjects (uniqueTerm _ _ _ seeing.1 h)
  exact ⟨n,fun e => n (e.symm ▸ outward),fun all => n (all _ _ seeing.2)⟩

/-- ST I. 85.2, co. Two acts of one power. -/
theorem reflecting_on_the_species_gives_it_a_secondary_place_as_object_while_it_serves_as_means_in_the_first_act
    (Act Thing : Type)
    (direct reflection : Act)
    (stone species : Thing)
    (objectOf meansFor : Act → Thing → Prop)
    (primaryCase : objectOf direct stone ∧ meansFor direct species)
    (reflectiveCase : objectOf reflection species)
    (primaryUnique : ∀ x y, objectOf direct x → objectOf direct y → x = y)
    (different : stone ≠ species)
    : (meansFor direct species ∧ objectOf reflection species ∧ ¬ objectOf direct species) ∧ direct ≠ reflection := by
  have n := fun h => different (primaryUnique _ _ primaryCase.1 h)
  exact ⟨⟨primaryCase.2,reflectiveCase,n⟩,fun e => n (e.symm ▸ reflectiveCase)⟩

/-- ST I. 85.2, ad 1 What is identical in act. -/
theorem the_identity_spoken_of_in_actual_understanding_can_be_an_identity_of_formal_content
    (Thing Content : Type)
    (stone species : Thing)
    (presents : Thing → Content)
    (inMind : Thing → Prop)
    (content : presents stone = presents species)
    (modes : ¬ inMind stone ∧ inMind species)
    : (presents stone = presents species ∧ stone ≠ species) ∧ ¬ (∀ x y, presents x = presents y → x = y) := by
  have n := fun e : stone = species => modes.1 (e.symm ▸ modes.2)
  exact ⟨⟨content,n⟩,fun all => n (all _ _ content)⟩

/-- ST I. 85.2, ad 2 The apple seen without its scent. -/
theorem a_coloured_fragrant_apple_can_be_seen_as_coloured_without_the_eye_representing_its_scent
    (Feature : Type)
    (colour scent : Feature)
    (inApple inSight : Feature → Prop)
    (objectCase : inApple colour ∧ inApple scent)
    (sightCase : inSight colour ∧ ¬ inSight scent)
    : (inApple scent ∧ ¬ inSight scent) ∧ colour ≠ scent ∧ ¬ (∀ f, inApple f → inSight f) := by
  exact ⟨⟨objectCase.2,sightCase.2⟩,fun e => sightCase.2 (e ▸ sightCase.1),fun all => sightCase.2 (all _ objectCase.2)⟩

/-- ST I. 85.2, ad 3 Reception, formation and expression. -/
theorem the_definition_signified_by_a_name_and_the_judgment_signified_by_an_assertion_are_products_of_the_informed_intellect
    (Item : Type)
    (definitionTerm formedJudgment receivedForm spokenName spokenSentence : Item)
    (signifies producesContent : Item → Item → Prop)
    (language : signifies spokenName definitionTerm ∧ signifies spokenSentence formedJudgment)
    (formation : producesContent receivedForm definitionTerm ∧ producesContent receivedForm formedJudgment)
    (distinction : definitionTerm ≠ receivedForm ∧ formedJudgment ≠ receivedForm)
    (determinate : ∀ s x y, signifies s x → signifies s y → x = y)
    : (producesContent receivedForm definitionTerm ∧ producesContent receivedForm formedJudgment) ∧ ¬ signifies spokenName receivedForm ∧ ¬ signifies spokenSentence receivedForm := by
  exact ⟨formation,fun h => distinction.1 (determinate _ _ _ language.1 h),fun h => distinction.2 (determinate _ _ _ language.2 h)⟩

end Aquinas.Prima
