import Scholasticism.Aquinas.TheSourceOfIntellectualLightAndItsParticipationInEachSoul

namespace Aquinas.Prima

/-- ST I. 79.5, arg. 1 What kind of separation excludes multiplication. -/
theorem the_objection_from_separation_requires_independence_of_subsistence_to_follow_from_independence_of_an_organ
    (Person Kind : Type)
    (first second : Person)
    (power : Person → Kind)
    (organFree separate : Kind → Prop)
    (independent : organFree (power first) ∧ organFree (power second))
    (inference : ∀ x, organFree x → separate x)
    (oneAgent : ∀ x y, separate x → separate y → x = y)
    : power first = power second ∧ separate (power first) := by
  have h := inference _ independent.1
  exact ⟨oneAgent _ _ h (inference _ independent.2),h⟩

/-- ST I. 79.5, arg. 2 What makes the universal one. -/
theorem unity_of_the_abstracted_content_requires_an_extra_uniqueness_claim_to_identify_two_explanatory_causes
    (Person Kind : Type)
    (first second : Person)
    (humanNature : Kind)
    (abstracts : Person → Kind → Prop)
    (common : abstracts first humanNature ∧ abstracts second humanNature)
    (distinct : first ≠ second)
    : (∃ k, abstracts first k ∧ abstracts second k) ∧ ¬ (∀ x y k, abstracts x k → abstracts y k → x = y) := by
  exact ⟨⟨_,common⟩,fun all => distinct (all _ _ _ common.1 common.2)⟩

/-- ST I. 79.5, arg. 3 Agreement on first conceptions. -/
theorem agreement_in_the_first_conceptions_supplies_identical_assent_without_identifying_the_principles_of_assent
    (Person Kind : Type)
    (first second : Person)
    (principle : Kind → Prop)
    (assents : Person → Kind → Prop)
    (power : Person → Person)
    (shared : ∀ x k, principle k → assents x k)
    (criterion : (∀ k, principle k → (assents first k ↔ assents second k)) → power first = power second)
    : power first = power second ∧ (∀ k, principle k → assents first k ∧ assents second k) := by
  exact ⟨criterion (fun k h => ⟨fun _ => shared _ _ h,fun _ => shared _ _ h⟩),fun k h => ⟨shared _ _ h,shared _ _ h⟩⟩

/-- ST I. 79.5, s. c. The light in what is illuminated. -/
theorem aristotles_light_analogy_distinguishes_the_light_received_in_each_person_even_under_one_source
    (Person Kind : Type)
    (first second : Person)
    (sun : Kind)
    (light : Person → Kind)
    (source : Kind → Kind)
    (subject : Kind → Person)
    (one : source (light first) = sun ∧ source (light second) = sun)
    (localLight : subject (light first) = first ∧ subject (light second) = second)
    (two : first ≠ second)
    : (light first ≠ light second ∧ source (light first) = sun) ∧ ¬ (∀ x y, source x = source y → x = y) := by
  have h := one_sun_is_compatible_with_distinct_illuminations_in_two_recipients Person Kind first second sun light source subject one localLight two
  exact ⟨⟨h.1.2,one.1⟩,h.2⟩

/-- ST I. 79.5, co. What follows on each hypothesis. -/
theorem the_separate_first_principle_common_to_two_souls_and_the_intrinsic_powers_of_those_souls_have_different_conditions_of_identity
    (Person Kind : Type)
    (first second : Person)
    (firstCause : Kind)
    (power external : Person → Kind)
    (bearer : Kind → Person)
    (common : external first = firstCause ∧ external second = firstCause)
    (persons : first ≠ second)
    (inherence : ∀ x, bearer (power x) = x)
    : (external first = external second ∧ power first ≠ power second) ∧ ¬ (∀ x y, external x = external y → power x = power y) := by
  have h := agent_intellects_are_individuated_by_their_bearers Person Kind first second power bearer persons inherence
  have e := common.1.trans common.2.symm
  exact ⟨⟨e,h⟩,fun all => h (all _ _ e)⟩

/-- ST I. 79.5, ad 1 Separation from an organ. -/
theorem the_agent_and_recipient_can_both_operate_without_an_organ_while_both_are_powers_of_the_soul
    (Kind : Type)
    (agent recipient : Kind)
    (organFree belongs subsistsApart : Kind → Prop)
    (received : organFree recipient)
    (nobility : organFree recipient → organFree agent)
    (intrinsic : belongs agent ∧ belongs recipient)
    (dependence : ∀ x, belongs x → ¬ subsistsApart x)
    : (organFree agent ∧ organFree recipient ∧ ¬ subsistsApart agent) ∧ ¬ (∀ x, organFree x → subsistsApart x) := by
  have a := nobility received
  have n := dependence _ intrinsic.1
  exact ⟨⟨a,received,n⟩,fun all => n (all _ a)⟩

/-- ST I. 79.5, ad 2 The scope of one in many. -/
theorem one_abstracting_power_can_refer_many_individual_instances_to_one_kind_without_being_the_only_power_to_do_so
    (Person Kind : Type)
    (first second : Person)
    (oneKind : Kind)
    (power : Person → Person)
    (abstracted : Person → Kind → Kind)
    (instanceOf : Kind → Kind → Prop)
    (manyCases : ∃ x y, x ≠ y ∧ instanceOf x oneKind ∧ instanceOf y oneKind)
    (scope : ∀ p x, instanceOf x oneKind → abstracted (power p) x = oneKind)
    (persons : power first ≠ power second)
    : (∃ x y, x ≠ y ∧ abstracted (power first) x = abstracted (power first) y ∧ abstracted (power second) x = abstracted (power first) y) ∧ power first ≠ power second := by
  obtain ⟨x,y,d,h,k⟩ := manyCases
  exact ⟨⟨x,y,d,(scope first x h).trans (scope first y k).symm,(scope second x h).trans (scope first y k).symm⟩,persons⟩

/-- ST I. 79.5, ad 2 A single object of understanding. -/
theorem distinct_intelligible_likenesses_of_a_common_form_allow_two_knowers_to_reach_one_object
    (Person Kind : Type)
    (first second : Person)
    (stone : Kind)
    (likeness : Person → Kind)
    (represents : Kind → Kind → Prop)
    (knows : Person → Kind → Prop)
    (distinct : likeness first ≠ likeness second)
    (both : represents (likeness first) stone ∧ represents (likeness second) stone)
    (rule : ∀ p k, represents (likeness p) k → knows p k)
    : (knows first stone ∧ knows second stone ∧ likeness first ≠ likeness second) ∧ ¬ (∀ p q k, knows p k → knows q k → likeness p = likeness q) := by
  have h := two_distinct_intelligible_likenesses_can_refer_to_one_stone_just_as_two_seers_can_perceive_one_color Person Kind first second stone likeness represents knows distinct both rule
  exact ⟨⟨h.1.1,h.1.2,distinct⟩,h.2⟩

/-- ST I. 79.5, ad 3 A common operation of one human species. -/
theorem the_same_first_principle_can_be_known_by_two_intrinsic_powers_derived_from_one_first_source
    (Person Kind : Type)
    (first second : Person)
    (principle : Kind)
    (power : Person → Kind)
    (bearer : Kind → Person)
    (origin : Kind → Kind)
    (recognizes : Person → Kind → Prop)
    (human : Person → Prop)
    (firstTruth : Kind → Prop)
    (people : human first ∧ human second)
    (truth : firstTruth principle)
    (commonAct : ∀ p k, human p → firstTruth k → recognizes p k)
    (commonRoot : ∀ p q, human p → human q → origin (power p) = origin (power q))
    (inherence : ∀ p, bearer (power p) = p)
    (distinct : first ≠ second)
    : (recognizes first principle ∧ recognizes second principle) ∧ (origin (power first) = origin (power second) ∧ power first ≠ power second) := by
  have d := agent_intellects_are_individuated_by_their_bearers Person Kind first second power bearer distinct inherence
  exact ⟨⟨commonAct _ _ people.1 truth,commonAct _ _ people.2 truth⟩,commonRoot _ _ people.1 people.2,d⟩

end Aquinas.Prima
