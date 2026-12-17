import Scholasticism.Aquinas.TheGoodSoughtForOneselfAndThePersonWhoReceivesIt
import Scholasticism.Lombard.OrderedAffectionAndEnemiesArguments

namespace Aquinas.Prima

/-- ST I. 60.4, arg. 1 Knowing oneself and another. -/
theorem different_cognitive_media_preclude_equal_modes_of_loving_only_under_the_transference_of_the_way_an_object_is_known
    (Person Kind : Type)
    (self other : Person)
    (medium manner : Person → Kind)
    (knowledge : medium self ≠ medium other)
    (transfer : ∀ a b, manner a = manner b → medium a = medium b)
    : manner self ≠ manner other ∧ self ≠ other := by
  exact ⟨fun e => knowledge (transfer _ _ e),fun e => knowledge (congrArg medium e)⟩

/-- ST I. 60.4, arg. 2 Derivative and primary friendship. -/
theorem derivative_affection_can_be_less_intense_while_still_wishing_the_other_a_good_in_the_same_manner
    (Person : Type)
    (self other : Person)
    (beneficent : Person → Prop)
    (strength : Person → Nat)
    (origin : strength other < strength self)
    (intent : beneficent self ∧ beneficent other)
    : strength self ≠ strength other ∧ (beneficent self ∧ beneficent other) := by
  exact ⟨(Nat.ne_of_lt origin).symm,intent⟩

/-- ST I. 60.4, arg. 3 The alleged loss of love in demons. -/
theorem if_natural_love_were_always_love_of_another_as_ones_end_then_a_fellow_angel_could_not_be_loved_naturally
    (Person : Type)
    (fallen holy : Person)
    (naturalLove asEnd hostility : Person → Person → Prop)
    (ultimate : ¬ asEnd fallen holy)
    (narrow : ∀ a b, naturalLove a b → asEnd a b)
    (opposition : hostility fallen holy)
    : ¬ naturalLove fallen holy ∧ hostility fallen holy := by
  exact ⟨fun l => ultimate (narrow _ _ l),opposition⟩

/-- ST I. 60.4, s. c. The scope of the saying in Sirach. -/
theorem the_generalization_from_living_things_that_love_their_like_to_angels_needs_a_principle_about_natural_likeness_beyond_animal_life
    (Person : Type)
    (first second : Person)
    (animal : Person → Prop)
    (alike loves : Person → Person → Prop)
    (likeness : alike first second)
    (outside : ¬ animal first)
    (ground : ∀ x y, alike x y → loves x y)
    : loves first second ∧ ¬ (∀ x y, alike x y → animal x) := by
  exact ⟨ground _ _ likeness,fun all => outside (all _ _ likeness)⟩

/-- ST I. 60.4, co. Generic agreement in a shared nature. -/
theorem two_angels_can_share_a_natural_ground_for_love_without_belonging_to_one_lowest_species
    (Person Kind : Type)
    (first second : Person)
    (commonNature : Kind)
    (species : Person → Kind)
    (angel material : Person → Prop)
    (shares : Person → Kind → Prop)
    (lovesUnder : Person → Person → Kind → Prop)
    (a : angel first)
    (distinct : first ≠ second)
    (individuation : ∀ x y, x ≠ y → species x = species y → material x)
    (immaterial : ∀ x, angel x → ¬ material x)
    (common : shares first commonNature ∧ shares second commonNature)
    (union : ∀ x y n, shares x n → shares y n → lovesUnder x y n)
    : lovesUnder first second commonNature ∧ species first ≠ species second := by
  have d := distinct_angels_differ_in_species Person Kind species angel material individuation immaterial first second a distinct
  have l := natural_love_by_community_of_nature Person Kind first second commonNature shares lovesUnder common.1 common.2 union
  exact ⟨l,d⟩

/-- ST I. 60.4, co. Citizen, kinsman and the propagation of a form. -/
theorem a_common_civic_association_and_a_common_natural_origin_can_support_loves_of_one_neighbor_under_different_respects
    (Person : Type)
    (relative citizen : Person)
    (sameCity commonParent civicAffection kinAffection : Person → Prop)
    (bonds : sameCity relative ∧ commonParent relative)
    (comparison : sameCity citizen ∧ ¬ commonParent citizen)
    (civic : ∀ x, sameCity x → civicAffection x)
    (natural : ∀ x, commonParent x → kinAffection x)
    : (civicAffection relative ∧ kinAffection relative) ∧ (civicAffection citizen ∧ ¬ (∀ x, sameCity x → commonParent x)) := by
  exact ⟨⟨civic _ bonds.1,natural _ bonds.2⟩,civic _ comparison.1,fun all => comparison.2 (all _ comparison.1)⟩

/-- ST I. 60.4, ad 1 On which side the comparison is made. -/
theorem knowing_that_both_subjects_exist_and_willing_for_both_are_compatible_with_unequal_cognitive_media_and_the_lovers_own_will_in_each_case
    (Person Kind : Type)
    (self other : Person)
    (knownToExist : Person → Prop)
    (medium willOf exercisedFor : Person → Kind)
    (knowledge : knownToExist self ∧ knownToExist other)
    (media : medium self ≠ medium other)
    (own : exercisedFor self = willOf self ∧ exercisedFor other = willOf self)
    (wills : willOf self ≠ willOf other)
    : (knownToExist self ∧ knownToExist other ∧ medium self ≠ medium other) ∧ exercisedFor self = exercisedFor other ∧ exercisedFor other ≠ willOf other := by
  exact ⟨⟨knowledge.1,knowledge.2,media⟩,own.1.trans own.2.symm,fun e => wills (own.2.symm.trans e)⟩

/-- ST I. 60.4, ad 2 As oneself and as much as oneself. -/
theorem the_same_good_can_be_willed_to_oneself_and_another_without_implicating_equal_intensity_of_natural_affection
    (Person Kind : Type)
    (self other : Person)
    (good : Kind)
    (wished : Person → Kind)
    (degree : Person → Nat)
    (benefits : wished self = good ∧ wished other = good)
    (unity : degree other < degree self)
    : wished self = wished other ∧ (degree other < degree self ∧ ¬ (∀ p q, wished p = wished q → degree p = degree q)) := by
  have k := Lombard.wishing_equal_beatitude_does_not_force_equal_intensity_of_affection self other good wished degree benefits.1 benefits.2 unity
  exact ⟨k.1,unity,k.2⟩

/-- ST I. 60.4, ad 3 The good desired and the person for whom it is desired. -/
theorem a_fallen_angel_can_love_a_fellow_angel_in_respect_of_nature_while_opposing_him_in_respect_of_justice
    (Person Kind : Type)
    (fallen holy : Person)
    (nature justice : Kind)
    (lovesUnder hatesUnder : Person → Person → Kind → Prop)
    (agree differ : Person → Person → Kind → Prop)
    (shared : agree fallen holy nature)
    (opposed : differ fallen holy justice)
    (common : ∀ x y r, agree x y r → lovesUnder x y r)
    (hatred : ∀ x y r, differ x y r → hatesUnder x y r)
    (opposedActs : ∀ x y r, lovesUnder x y r → ¬ hatesUnder x y r)
    : (lovesUnder fallen holy nature ∧ hatesUnder fallen holy justice) ∧ nature ≠ justice := by
  have l := common _ _ _ shared
  have h := hatred _ _ _ opposed
  exact ⟨⟨l,h⟩,fun e => opposedActs _ _ _ (e ▸ l) h⟩

end Aquinas.Prima
