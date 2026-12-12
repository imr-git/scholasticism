import Scholasticism.Aquinas.PersonalNounsPredicatedOfOneDivineNature

namespace Aquinas.Prima

/-- ST I. 39.7, arg. 1 Two ways an attribution can mislead. -/
theorem exclusive_possession_and_a_greater_share_are_two_distinct_misreadings_of_an_appropriation
    (Person : Type)
    (father son : Person)
    (measure : Person → Nat)
    (bears : Person → Prop)
    (different : son ≠ father)
    (possessed : bears father ∧ bears son)
    (equal : measure son = measure father)
    : ¬ (∀ p, bears p → p = father) ∧ ¬ (measure son < measure father) := ⟨fun only => different (only _ possessed.2),by simp [equal]⟩

/-- ST I. 39.7, arg. 2 Treating one person as another’s form. -/
theorem the_identification_of_an_appropriated_attribute_with_the_form_of_another_person_would_erase_their_distinction
    (Person : Type)
    (father son : Person)
    (formOf : Person → Person → Prop)
    (different : son ≠ father)
    (sameSubject : ∀ f p, formOf f p → f = p)
    : ¬ formOf son father ∧ ¬ (∀ p q, p ≠ q → formOf p q) := by
  have no : ¬ formOf son father := fun h => different (sameSubject _ _ h)
  exact ⟨no,fun all => no (all _ _ different)⟩

/-- ST I. 39.7, arg. 3 The objection from priority. -/
theorem opposite_priorities_in_one_strict_order_cannot_jointly_ground_an_appropriation
    (Kind : Type)
    (common personal : Kind)
    (prior : Kind → Kind → Prop)
    (first : prior common personal)
    (orderRule : ∀ x y, prior x y → ¬ prior y x)
    : ¬ prior personal common ∧ ¬ (prior common personal ∧ prior personal common) := ⟨orderRule _ _ first,fun h => (orderRule _ _ h.1) h.2⟩

/-- ST I. 39.7, s. c. Christ the power and wisdom of God. -/
theorem pauls_naming_christ_power_and_wisdom_uses_a_personal_reference_without_removing_those_perfections_from_the_father
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (power wisdom : Kind → Prop)
    (namedChrist : Person → Prop)
    (consubstantial : nature father = nature son)
    (mighty : power (nature father))
    (wise : wisdom (nature son))
    (paul : namedChrist son)
    (personal : father ≠ son)
    : (namedChrist son ∧ power (nature son) ∧ wisdom (nature son)) ∧ wisdom (nature father) ∧ ¬ (∀ p, wisdom (nature p) → p = son) := by
  have common := Lombard.appropriation_leaves_common_perfections_entire father son nature power wisdom consubstantial mighty wise
  exact ⟨⟨paul,common.1,wise⟩,common.2,fun only => personal (only _ common.2)⟩

/-- ST I. 39.7, co. Why appropriation can teach. -/
theorem an_attribute_known_from_creatures_can_illustrate_a_revealed_personal_property_without_demonstrating_it
    (Kind : Type)
    (perfection origin : Kind)
    (natural byEffects shared personal revealed : Kind → Prop)
    (illustrates : Kind → Kind → Prop)
    (route : ∀ k, natural k → byEffects k)
    (cause : ∀ k, byEffects k → shared k)
    (exclusive : ∀ k, personal k → ¬ shared k)
    (sample : natural perfection ∧ personal origin)
    (faith : revealed origin)
    (analogy : illustrates perfection origin)
    : (shared perfection ∧ revealed origin ∧ illustrates perfection origin) ∧ ¬ natural origin ∧ ¬ (∀ a p, natural a → illustrates a p → natural p) := by
  have h := the_inference_from_a_created_effect_cannot_single_out_a_personal_property_when_its_causal_power_is_common Kind perfection origin natural byEffects shared personal route cause exclusive sample
  exact ⟨⟨h.1.1,faith,analogy⟩,h.1.2,fun transfer => h.1.2 (transfer _ _ sample.1 analogy)⟩

/-- ST I. 39.7, co. The two routes of appropriation. -/
theorem resemblance_to_the_word_and_correction_of_bodily_weakness_are_different_reasons_to_select_an_attribute
    (Person Kind : Type)
    (son father : Person)
    (intelligence power : Kind)
    (resembles corrects manifests : Kind → Person → Prop)
    (word : resembles intelligence son)
    (elder : corrects power father ∧ ¬ resembles power father)
    (positive : ∀ x p, resembles x p → manifests x p)
    (negative : ∀ x p, corrects x p → manifests x p)
    : manifests intelligence son ∧ manifests power father ∧ ¬ (∀ x p, manifests x p → resembles x p) := ⟨positive _ _ word,negative _ _ elder.1,fun all => elder.2 (all _ _ (negative _ _ elder.1))⟩

/-- ST I. 39.7, ad 1 Manifestation without exclusive possession. -/
theorem appropriating_common_unity_to_the_father_admits_a_distinct_person_who_possesses_it_equally
    (Person : Type)
    (father son : Person)
    (unified : Person → Prop)
    (degree : Person → Nat)
    (common : ∀ p, unified p)
    (distinct : son ≠ father)
    (shared : degree father = degree son)
    : (unified father ∧ unified son) ∧ ¬ (∀ p, unified p → p = father) ∧ ¬ (degree son < degree father) := by
  have limit := Lombard.the_sons_possession_of_essential_unity_excludes_the_exclusive_reading_of_its_appropriation_to_the_father father son unified common distinct
  exact ⟨⟨limit.1,common son⟩,limit.2,by simp [shared]⟩

/-- ST I. 39.7, ad 2 The answer from Augustine. -/
theorem the_father_is_wise_without_deriving_his_essential_being_from_the_wisdom_he_begets
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (wise : Kind → Prop)
    (byWisdom byBeing fatherBorn fatherMade : Prop)
    (identity : nature father = nature son)
    (wiseSon : wise (nature son))
    (simplicity : byWisdom → byBeing)
    (modes : byBeing → fatherBorn ∨ fatherMade)
    (unborn : ¬ fatherBorn)
    (unmade : ¬ fatherMade)
    : (wise (nature father) ∧ wise (nature son)) ∧ ¬ byBeing ∧ ¬ byWisdom := by
  have h := Lombard.wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode byWisdom byBeing fatherBorn fatherMade simplicity modes unborn unmade
  exact ⟨⟨identity.symm ▸ wiseSon,wiseSon⟩,h⟩

/-- ST I. 39.7, ad 3 An attribute absolutely and under its appropriation. -/
theorem body_color_and_colored_body_exhibit_the_two_successive_priorities_in_the_reply
    (Kind : Type)
    (body color whiteBody common property appropriated : Kind)
    (before : Kind → Kind → Prop)
    (physical : before body color ∧ before color whiteBody)
    (doctrinal : before common property ∧ before property appropriated)
    (chain : ∀ x y z, before x y → before y z → before x z)
    (noSelf : ∀ x, ¬ before x x)
    : (before body whiteBody ∧ body ≠ whiteBody) ∧ before common appropriated ∧ common ≠ appropriated := by
  have b := chain _ _ _ physical.1 physical.2
  have a := chain _ _ _ doctrinal.1 doctrinal.2
  exact ⟨⟨b,fun eq => noSelf _ (eq ▸ b)⟩,a,fun eq => noSelf _ (eq ▸ a)⟩

end Aquinas.Prima
