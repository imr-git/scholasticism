import Scholasticism.Lombard.CreatedVestigeArguments
import Scholasticism.Aquinas.TheAstronomersEclipseTheRainBirdAndAugustinesQuestionAboutDreams

namespace Aquinas.Prima

/-- ST I. 87.1, arg. 1 Self-love requires a known self. -/
theorem augustines_self_love_argument_gives_a_known_self_without_showing_that_its_nature_was_first_known_by_a_definition
    (State : Type)
    (inquiry : State)
    (loves knows remembers definesMind : State → Prop)
    (loveLaw : ∀ s, loves s → knows s)
    (inquiryCase : loves inquiry ∧ ¬ definesMind inquiry)
    : (knows inquiry ∧ ¬ definesMind inquiry) ∧ (∀ s, ¬ knows s → ¬ loves s) ∧ (((∀ s, (loves s ∨ remembers s) → knows s) ↔ (∀ s, remembers s → knows s))) := by
  have h := Lombard.adding_self_remembrance_to_the_argument_from_self_love_requires_a_separate_premise_about_knowledge loves knows remembers loveLaw
  exact ⟨⟨loveLaw _ inquiryCase.1,inquiryCase.2⟩,h.2.1,h.1⟩

/-- ST I. 87.1, arg. 2 A difference within the genus. -/
theorem a_common_intellectual_genus_does_not_make_the_mode_of_self_knowledge_common_to_an_angel_and_a_human
    (Being : Type)
    (angel human : Being)
    (intellectual alreadyActual byEssence : Being → Prop)
    (shared : intellectual angel ∧ intellectual human)
    (contrast : alreadyActual angel ∧ ¬ alreadyActual human)
    (route : ∀ x, byEssence x ↔ alreadyActual x)
    : (byEssence angel ∧ ¬ byEssence human) ∧ ¬ (∀ x, intellectual x → byEssence x) := by
  have h := fun yes => contrast.2 ((route _).mp yes)
  exact ⟨⟨(route _).mpr contrast.1,h⟩,fun all => h (all _ shared.2)⟩

/-- ST I. 87.1, arg. 3 Identity in actual intellection. -/
theorem a_form_shared_in_an_actual_act_of_intellection_need_not_be_an_act_already_inherent_in_the_unexercised_power
    (Stage Form : Type)
    (early late : Stage)
    (form : Form)
    (canReceive hasForm : Stage → Form → Prop)
    (knowsBy : Stage → Form → Prop)
    (capacity : canReceive early form ∧ ¬ hasForm early form)
    (reception : hasForm late form)
    (knowing : ∀ s f, knowsBy s f ↔ hasForm s f)
    : (¬ knowsBy early form ∧ knowsBy late form) ∧ ¬ (∀ s f, canReceive s f → knowsBy s f) := by
  have h := fun yes => capacity.2 ((knowing _ _).mp yes)
  exact ⟨⟨h,(knowing _ _).mpr reception⟩,fun all => h (all _ _ capacity.1)⟩

/-- ST I. 87.1, s. c. The intellect as an intelligible object. -/
theorem the_intellect_itself_can_become_an_object_under_the_condition_that_makes_other_actual_intelligibles_known
    (Object Form : Type)
    (mind nature : Object)
    (species : Form)
    (madeActual reaches : Object → Form → Prop)
    (received : madeActual mind species ∧ madeActual nature species)
    (rule : ∀ x f, madeActual x f → reaches x f)
    : (reaches mind species ∧ reaches nature species) ∧ (∃ f, reaches mind f ∧ reaches nature f) := by
  have m := rule _ _ received.1
  have n := rule _ _ received.2
  exact ⟨⟨m,n⟩,⟨species,m,n⟩⟩

/-- ST I. 87.1, co. Actuality as a condition of knowing. -/
theorem a_potential_colour_requires_actual_coloration_to_be_seen_and_prime_matter_is_known_by_its_relation_to_form
    (Object : Type)
    (bare coloured matter : Object)
    (canHaveColour hasColour seen consideredThroughForm : Object → Prop)
    (latent : canHaveColour bare ∧ ¬ hasColour bare)
    (actual : seen coloured)
    (condition : ∀ x, seen x → hasColour x)
    (underlying : consideredThroughForm matter ∧ ¬ seen matter)
    : (¬ seen bare ∧ hasColour coloured) ∧ (∃ x, consideredThroughForm x ∧ ¬ seen x) ∧ ¬ (∀ x, canHaveColour x → seen x) := by
  have n := fun yes => latent.2 (condition _ yes)
  exact ⟨⟨n,condition _ actual⟩,⟨matter,underlying⟩,fun all => n (all _ latent.1)⟩

/-- ST I. 87.1, co. Three degrees of actuality. -/
theorem an_angels_knowing_its_own_essence_is_compatible_with_needing_a_likeness_to_know_something_else
    (Being Object : Type)
    (god angel : Being)
    (own other : Object)
    (byEssence byLikeness : Being → Object → Prop)
    (divine : ∀ x, byEssence god x)
    (angelicSelf : byEssence angel own)
    (creaturely : byLikeness angel other ∧ ¬ byEssence angel other)
    : (byEssence god other ∧ ¬ byEssence angel other) ∧ byEssence angel own ∧ byLikeness angel other ∧ god ≠ angel := by
  exact ⟨⟨divine _,creaturely.2⟩,angelicSelf,creaturely.1,fun e => creaturely.2 (e ▸ divine other)⟩

/-- ST I. 87.1, co. The fact of thinking and its nature. -/
theorem socrates_can_recognize_that_he_thinks_while_still_having_to_inquire_into_the_nature_of_thought
    (Subject Act : Type)
    (socrates : Subject)
    (thought : Act)
    (performs aware : Subject → Act → Prop)
    (recognizesSelf definesMind : Subject → Prop)
    (thinking : performs socrates thought)
    (reflexive : ∀ x t, performs x t → aware x t)
    (recognition : ∀ x t, performs x t → aware x t → recognizesSelf x)
    (unresolved : ¬ definesMind socrates)
    : (recognizesSelf socrates ∧ ¬ definesMind socrates) ∧ ¬ (∀ x, recognizesSelf x → definesMind x) := by
  have h := a_mind_perceives_its_existence_through_its_present_operation Subject Act socrates thought performs aware recognizesSelf thinking reflexive recognition
  exact ⟨⟨h,unresolved⟩,fun all => unresolved (all _ h)⟩

/-- ST I. 87.1, co. Augustine on reporting and recognizing. -/
theorem anothers_report_of_his_present_thought_and_a_common_truth_about_mind_have_different_conditions_of_access
    (Claim : Type)
    (ownReport commonTruth : Claim)
    (heard trusted seesForOneself : Claim → Prop)
    (speech : heard ownReport ∧ heard commonTruth)
    (testimony : trusted ownReport ∧ ¬ seesForOneself ownReport)
    (recognition : seesForOneself commonTruth)
    : (trusted ownReport ∧ ¬ seesForOneself ownReport) ∧ (heard commonTruth ∧ seesForOneself commonTruth) ∧ ¬ (∀ c, heard c → seesForOneself c) := by
  exact ⟨testimony,⟨speech.2,recognition⟩,fun all => testimony.2 (all _ speech.1)⟩

/-- ST I. 87.1, ad 1 Two senses of knowing through itself. -/
theorem being_the_thing_itself_that_is_known_does_not_exclude_reaching_it_through_its_operation
    (Object : Type)
    (mind principle : Object)
    (properObject mediated : Object → Prop)
    (mindCase : properObject mind ∧ mediated mind)
    (principleCase : properObject principle ∧ ¬ mediated principle)
    : (properObject mind ∧ mediated mind) ∧ mind ≠ principle ∧ ¬ (∀ x, properObject x → ¬ mediated x) := by
  exact ⟨mindCase,fun e => principleCase.2 (e ▸ mindCase.2),fun all => all _ mindCase.1 mindCase.2⟩

/-- ST I. 87.1, ad 2 The agent intellect and the angel. -/
theorem actualizing_an_object_for_a_knower_and_being_an_actually_intelligible_subsistent_essence_are_distinct_roles
    (Power : Type)
    (agent angel : Power)
    (actualizesImages actualAsFirstObject : Power → Prop)
    (abstraction : actualizesImages agent ∧ ¬ actualAsFirstObject agent)
    (angelic : actualAsFirstObject angel)
    : agent ≠ angel ∧ ¬ (∀ x, actualizesImages x → actualAsFirstObject x) := by
  exact ⟨fun e => abstraction.2 (e.symm ▸ angelic),fun all => abstraction.2 (all _ abstraction.1)⟩

/-- ST I. 87.1, ad 3 Averroes and the scope of the Aristotelian identity. -/
theorem the_immateriality_of_an_abstracted_likeness_does_not_transfer_to_the_essence_of_its_material_original
    (Object Form : Type)
    (material angel : Object)
    (species : Form)
    (through : Object → Form → Prop)
    (formImmaterial : Form → Prop)
    (essenceImmaterial : Object → Prop)
    (sensory : through material species ∧ formImmaterial species ∧ ¬ essenceImmaterial material)
    (separateCase : essenceImmaterial angel)
    : (∃ f, through material f ∧ formImmaterial f) ∧ material ≠ angel ∧ ¬ (∀ x f, through x f → formImmaterial f → essenceImmaterial x) := by
  exact ⟨⟨species,sensory.1,sensory.2.1⟩,fun e => sensory.2.2 (e.symm ▸ separateCase),fun all => sensory.2.2 (all _ _ sensory.1 sensory.2.1)⟩

end Aquinas.Prima
