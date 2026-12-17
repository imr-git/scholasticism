import Scholasticism.Aquinas.SourcesObjectsAndActsOfWisdomDisputed
import Scholasticism.Aquinas.CommonIndwellingAndThePersonalConditionOfMission

namespace Aquinas.Prima

/-- ST I. 43.5, arg. 1 One Spirit working all gifts. -/
theorem attributing_all_gifts_to_the_spirit_excludes_a_mission_of_the_son_only_if_attribution_is_exclusive
    (Person Kind : Type)
    (son spirit : Person)
    (grace : Kind → Prop)
    (attributed signifies : Kind → Person → Prop)
    (paul : ∀ g, grace g → attributed g spirit)
    (exclusive : ∀ g p q, attributed g p → signifies g q → q = p)
    (distinction : son ≠ spirit)
    : ¬ (∃ g, grace g ∧ signifies g son) := by
  rintro ⟨g,h,s⟩
  exact distinction (exclusive _ _ _ (paul _ h) s)

/-- ST I. 43.5, arg. 2 A knowing subject lacking charity. -/
theorem pauls_case_of_all_knowledge_without_charity_excludes_intellect_alone_as_a_sufficient_sign_of_mission
    (Person : Type)
    (knower : Person)
    (knows hasCharity sanctifying : Person → Prop)
    (paul : knows knower ∧ ¬ hasCharity knower)
    (requisite : ∀ p, sanctifying p → hasCharity p)
    : (knows knower ∧ ¬ sanctifying knower) ∧ ¬ (∀ p, knows p → sanctifying p) := by
  have no := fun g => paul.2 (requisite _ g)
  exact ⟨⟨paul.1,no⟩,fun law => no (law _ paul.1)⟩

/-- ST I. 43.5, arg. 3 Does sufficiency make the second mission superfluous. -/
theorem two_distinct_missions_would_make_one_superfluous_if_a_shared_end_exhausted_their_significance
    (Kind : Type)
    (wordMission loveMission : Kind)
    (sanctifies superfluous : Kind → Prop)
    (difference : wordMission ≠ loveMission)
    (sufficient : sanctifies wordMission ∧ sanctifies loveMission)
    (collapse : ∀ x y, x ≠ y → sanctifies x → sanctifies y → superfluous x ∨ superfluous y)
    : superfluous wordMission ∨ superfluous loveMission := collapse _ _ difference sufficient.1 sufficient.2

/-- ST I. 43.5, s. c. Send her from heaven. -/
theorem the_prayer_for_wisdom_to_labour_with_the_petitioner_admits_a_mission_without_bodily_appearance
    (Kind : Type)
    (petition : Kind)
    (asksSending asksInstruction asksAppearance : Kind → Prop)
    (wisdom : asksSending petition ∧ asksInstruction petition)
    (inward : ¬ asksAppearance petition)
    : (∃ p, asksSending p ∧ asksInstruction p ∧ ¬ asksAppearance p) ∧ ¬ (∀ p, asksSending p → asksAppearance p) := ⟨⟨petition,wisdom.1,wisdom.2,inward⟩,fun general => inward (general _ wisdom.1)⟩

/-- ST I. 43.5, co. Which indwelling persons are from another. -/
theorem common_new_indwelling_and_distinct_personal_origins_identify_the_two_invisible_missions
    (Person : Type)
    (father son spirit : Person)
    (comesFromAnother newDwelling invisibleMission : Person → Prop)
    (origins : comesFromAnother son ∧ comesFromAnother spirit)
    (fatherFromNone : ¬ comesFromAnother father)
    (abode : newDwelling father ∧ newDwelling son ∧ newDwelling spirit)
    (criterion : ∀ p, invisibleMission p ↔ newDwelling p ∧ comesFromAnother p)
    : (invisibleMission son ∧ invisibleMission spirit) ∧ (newDwelling father ∧ ¬ invisibleMission father) := by
  exact ⟨⟨(criterion _).2 ⟨abode.2.1,origins.1⟩,(criterion _).2 ⟨abode.2.2,origins.2⟩⟩,abode.1,fun m => fatherFromNone ((criterion _).1 m).2⟩

/-- ST I. 43.5, ad 1 Attribution under two descriptions. -/
theorem intellectual_grace_belongs_to_the_spirit_as_a_gift_and_is_appropriated_to_the_word_under_its_specific_character
    (Person Kind : Type)
    (son spirit : Person)
    (wisdom : Kind)
    (gift intellectual : Kind → Prop)
    (attributedAsGift appropriatedByEffect : Kind → Person → Prop)
    (caseData : gift wisdom ∧ intellectual wisdom)
    (common : ∀ x, gift x → attributedAsGift x spirit)
    (special : ∀ x, intellectual x → appropriatedByEffect x son)
    (distinct : son ≠ spirit)
    : (attributedAsGift wisdom spirit ∧ appropriatedByEffect wisdom son) ∧ ¬ (∀ g p q, attributedAsGift g p → appropriatedByEffect g q → q = p) := by
  have f := common _ caseData.1
  have s := special _ caseData.2
  exact ⟨⟨f,s⟩,fun exclusive => distinct (exclusive _ _ _ f s)⟩

/-- ST I. 43.5, ad 2 Perception and affect. -/
theorem conformity_to_the_word_breathing_love_requires_a_knowledge_that_issues_in_love
    (Person : Type)
    (learner bystander : Person)
    (instructed loves experiential conformsWord conformsLove : Person → Prop)
    (cases : (instructed learner ∧ loves learner) ∧ (instructed bystander ∧ ¬ loves bystander))
    (perception : ∀ p, experiential p ↔ instructed p ∧ loves p)
    (word : ∀ p, conformsWord p ↔ experiential p)
    (spirit : ∀ p, conformsLove p ↔ loves p)
    : (conformsWord learner ∧ conformsLove learner) ∧ (instructed bystander ∧ ¬ conformsWord bystander) ∧ ¬ (∀ p, instructed p → experiential p) := by
  have no := fun e => cases.2.2 ((perception _).1 e).2
  exact ⟨⟨(word _).2 ((perception _).2 cases.1),(spirit _).2 cases.1.2⟩,⟨cases.2.1,fun w => no ((word _).1 w)⟩,fun law => no (law _ cases.2.1)⟩

/-- ST I. 43.5, ad 2 Which knowledge Augustine calls a word with love. -/
theorem augustines_approval_of_knowing_what_a_vice_is_does_not_approve_the_vice
    (Kind : Type)
    (intemperance itsDefinition : Kind)
    (known approved : Kind → Prop)
    (analysis : known intemperance ∧ known itsDefinition)
    (response : ¬ approved intemperance ∧ approved itsDefinition)
    : (intemperance ≠ itsDefinition ∧ approved itsDefinition) ∧ ¬ (∀ x, known x → approved x) := ⟨⟨fun e => response.1 (e.symm ▸ response.2),response.2⟩,fun law => response.1 (law _ analysis.1)⟩

/-- ST I. 43.5, ad 2 Wisdom and the taste of knowledge. -/
theorem the_latin_analogy_of_tasted_knowledge_supports_an_exposition_without_determining_the_meaning_of_sirach_in_every_language
    (Kind : Type)
    (latin greek : Kind)
    (hasWordplay describesExperience : Kind → Prop)
    (latinText : hasWordplay latin)
    (greekText : ¬ hasWordplay greek)
    (image : ∀ language, hasWordplay language → describesExperience language)
    : (describesExperience latin ∧ ¬ (∀ language, hasWordplay language)) ∧ latin ≠ greek := by
  have h := Aquinas.SourcesObjectsAndActsOfWisdomDisputed.a_latin_wordplay_absent_in_greek_cannot_by_itself_establish_a_reading_independent_of_the_language hasWordplay latin greek latinText greekText
  exact ⟨⟨image _ h.1,h.2⟩,fun e => greekText (e ▸ latinText)⟩

/-- ST I. 43.5, ad 3 How the missions can always accompany one another. -/
theorem a_common_root_in_sanctifying_grace_gives_coincident_missions_with_distinct_origins_and_effects
    (Person Kind : Type)
    (word love : Kind)
    (root illuminated kindled wordSent loveSent : Person → Prop)
    (origin effect : Kind → Kind)
    (pairs : origin word ≠ origin love ∧ effect word ≠ effect love)
    (gifts : ∀ p, root p → illuminated p ∧ kindled p)
    (w : ∀ p, wordSent p ↔ root p ∧ illuminated p)
    (l : ∀ p, loveSent p ↔ root p ∧ kindled p)
    : (origin word ≠ origin love ∧ effect word ≠ effect love) ∧ (∀ p, wordSent p ↔ loveSent p) := by
  refine ⟨pairs,fun p => ⟨?_,?_⟩⟩
  · intro h
    have r := ((w p).1 h).1
    exact (l p).2 ⟨r,(gifts _ r).2⟩
  · intro h
    have r := ((l p).1 h).1
    exact (w p).2 ⟨r,(gifts _ r).1⟩

end Aquinas.Prima
