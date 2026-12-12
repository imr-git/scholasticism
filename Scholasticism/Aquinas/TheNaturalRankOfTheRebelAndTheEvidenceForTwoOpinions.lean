import Scholasticism.Aquinas.TheSerpentsWalkAndTheSuccessionOfAngelicChoices
import Scholasticism.Lombard.AngelicGraceAndPowerArguments

namespace Aquinas.Prima

/-- ST I. 63.7, arg. 1 A covering cherub in Ezekiel. -/
theorem being_called_a_cherub_excludes_supreme_rank_only_when_the_titular_description_fixes_membership_in_the_lower_order
    (Person : Type)
    (rebel seraph : Person)
    (namedCherub inCherub inSeraph : Person → Prop)
    (rank : Person → Nat)
    (title : namedCherub rebel)
    (membership : ∀ p, namedCherub p → inCherub p)
    (exemplar : inSeraph seraph)
    (order : ∀ x y, inCherub x → inSeraph y → rank x < rank y)
    : rank rebel < rank seraph ∧ ¬ (∀ p, rank p ≤ rank rebel) := by
  have lt := order _ _ (membership _ title) exemplar
  exact ⟨lt,fun all => (Nat.not_le_of_lt lt) (all _)⟩

/-- ST I. 63.7, arg. 2 The creator’s intention for a rational creature. -/
theorem a_failure_of_the_highest_creature_to_attain_beatitude_frustrates_the_divine_order_only_if_that_order_requires_each_highest_subject_to_attain_it
    (Person : Type)
    (highest : Person)
    (ordered falls attains : Person → Prop)
    (frustrated : Prop)
    (endRule : ordered highest)
    (failure : ∀ p, falls p → ¬ attains p)
    (premise : ordered highest → ¬ attains highest → frustrated)
    (orderSecure : ¬ frustrated)
    : ¬ falls highest := by
  exact fun f => orderSecure (premise endRule (failure _ f))

/-- ST I. 63.7, arg. 3 The limit of an argument from inclination. -/
theorem a_stronger_inclination_can_support_a_comparative_estimate_of_stability_while_stopping_short_of_making_fall_impossible
    (lower higher : Nat)
    (positive : 0 < higher)
    (smaller : higher < lower)
    : higher ≠ 0 ∧ (0 < lower ∧ higher < lower) := by
  omega

/-- ST I. 63.7, s. c. Gregory’s reading of the precious stones. -/
theorem gregorys_comparison_with_every_host_implies_strict_superiority_to_each_other_angel_under_the_interpretation_of_ezekiels_stones
    (Person Kind Stone : Type)
    (rebel : Person)
    (rank : Person → Nat)
    (inHost : Person → Kind → Prop)
    (signifies : Stone → Kind → Prop)
    (beneath : Kind → Person → Prop)
    (orders : ∀ p, p ≠ rebel → (∃ h, inHost p h))
    (stones : ∀ h, ∃ s, signifies s h)
    (covering : ∀ s h, signifies s h → beneath h rebel)
    (comparison : ∀ p h, p ≠ rebel → inHost p h → beneath h rebel → rank p < rank rebel)
    : (∀ p, p ≠ rebel → rank p < rank rebel) ∧ ¬ (∃ p, p ≠ rebel ∧ rank p = rank rebel) := by
  have bounds := Lombard.the_stones_read_as_all_the_angelic_hosts_extend_the_strict_comparison_to_every_other_angel rebel rank inHost signifies beneath orders stones covering comparison
  exact ⟨bounds.1,fun ⟨p,n,e⟩ => n (bounds.2 _ e)⟩

/-- ST I. 63.7, co. The extent of the terrestrial office. -/
theorem the_chief_of_the_terrestrial_order_can_rank_below_another_angel_while_some_of_his_own_order_remain_good
    (Person : Type)
    (chief faithful higher : Person)
    (earthly fallen : Person → Prop)
    (rank : Person → Nat)
    (earth : earthly chief ∧ earthly faithful)
    (moral : fallen chief ∧ ¬ fallen faithful)
    (head : ∀ x, earthly x → rank x ≤ rank chief)
    (above : rank chief < rank higher)
    : (earthly faithful ∧ rank faithful ≤ rank chief) ∧ ¬ (∀ p, rank p ≤ rank chief) ∧ chief ≠ faithful := by
  exact ⟨⟨earth.2,head _ earth.2⟩,fun all => (Nat.not_le_of_lt above) (all _),fun e => moral.2 (e ▸ moral.1)⟩

/-- ST I. 63.7, co. Two comparisons, two directions. -/
theorem the_ranking_from_proneness_and_the_ranking_from_a_motive_for_pride_can_point_in_opposite_directions
    (Person : Type)
    (higher lower : Person)
    (outranks lessProne strongerOccasion : Person → Person → Prop)
    (hasOccasion : Person → Prop)
    (rank : outranks higher lower)
    (stability : ∀ x y, outranks x y → lessProne x y)
    (pride : ∀ x y, outranks x y → strongerOccasion x y)
    (lowerCase : hasOccasion lower)
    (more : ∀ x y, strongerOccasion x y → hasOccasion y → hasOccasion x)
    : (lessProne higher lower ∧ strongerOccasion higher lower) ∧ (hasOccasion lower ∧ hasOccasion higher) := by
  have c := two_considerations_in_ranking_the_first_fallen_angel Person higher lower lessProne strongerOccasion outranks rank stability pride
  exact ⟨c,lowerCase,more _ _ c.2 lowerCase⟩

/-- ST I. 63.7, ad 1 The names Cherub and Seraph. -/
theorem knowledge_can_remain_in_the_rebel_while_the_charity_signified_by_seraph_cannot_coexist_with_mortal_sin
    (Person : Type)
    (rebel : Person)
    (knowledge sin charity cherubicDescription seraphicDescription : Person → Prop)
    (caseRebel : knowledge rebel ∧ sin rebel)
    (knowledgeName : ∀ p, knowledge p → cherubicDescription p)
    (burning : ∀ p, seraphicDescription p → charity p)
    (opposition : ∀ p, charity p → ¬ sin p)
    : (cherubicDescription rebel ∧ ¬ seraphicDescription rebel) ∧ ¬ (∀ p, knowledge p → charity p) := by
  have n := fun c => opposition rebel c caseRebel.2
  exact ⟨⟨knowledgeName _ caseRebel.1,fun f => n (burning _ f)⟩,fun all => n (all _ caseRebel.1)⟩

/-- ST I. 63.7, ad 2 Two descriptions of the outcome. -/
theorem the_creatures_failure_to_reach_its_due_end_can_still_fall_under_an_order_that_includes_just_judgment
    (Person : Type)
    (saved fallen : Person)
    (attains judged foreknown ordered : Person → Prop)
    (outcomes : attains saved ∧ ¬ attains fallen)
    (judgment : judged fallen)
    (knowledge : foreknown saved ∧ foreknown fallen)
    (rule : ∀ p, foreknown p → (attains p ∨ judged p) → ordered p)
    : (ordered saved ∧ ordered fallen) ∧ (¬ attains fallen ∧ ¬ (∀ p, ordered p → attains p)) := by
  have s := rule _ knowledge.1 (Or.inl outcomes.1)
  have f := rule _ knowledge.2 (Or.inr judgment)
  exact ⟨⟨s,f⟩,outcomes.2,fun all => outcomes.2 (all _ f)⟩

/-- ST I. 63.7, ad 3 Inclination and necessity. -/
theorem a_greater_inclination_to_good_in_the_highest_angel_is_compatible_with_an_available_choice_contrary_to_it
    (Person : Type)
    (highest lower : Person)
    (strength : Person → Nat)
    (canRefuse necessitated : Person → Prop)
    (rank : strength lower < strength highest)
    (openCase : canRefuse highest)
    (fixed : ∀ p, necessitated p → ¬ canRefuse p)
    : (strength lower < strength highest ∧ ¬ necessitated highest) ∧ ¬ (∀ p q, strength q < strength p → necessitated p) := by
  have n := fun f => fixed _ f openCase
  exact ⟨⟨rank,n⟩,fun all => n (all _ _ rank)⟩

end Aquinas.Prima
