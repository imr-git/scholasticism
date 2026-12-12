import Scholasticism.Aquinas.TheIndividualChargeAndTheGoodOfAWholeCommunity

namespace Aquinas.Prima

/-- ST I. 113.3, arg. 1 Greater than whom?. -/
theorem superiority_to_another_guardian_does_not_place_an_angel_above_every_member_of_the_lowest_order
    (Agent Rank : Type)
    (greater lesser : Agent)
    (rank : Agent → Rank)
    (lowest : Rank)
    (honor : Agent → Nat)
    (positions : rank greater = lowest ∧ rank lesser = lowest)
    (degree : honor lesser < honor greater)
    : (honor lesser < honor greater ∧ rank greater = rank lesser) ∧ ¬ (∀ x y, honor x < honor y → rank x ≠ rank y) := by
  have eq := positions.1.trans positions.2.symm
  exact ⟨⟨degree,eq⟩,fun rule => rule _ _ degree eq.symm⟩

/-- ST I. 113.3, arg. 2 The end and the individual assignment. -/
theorem being_sent_for_the_good_of_the_heirs_of_salvation_does_not_assign_every_envoy_an_individual_ward
    (Agent : Type)
    (prince : Agent)
    (sent forHeirs watchesPeople hasPersonalCharge : Agent → Prop)
    (commission : sent prince ∧ watchesPeople prince)
    (endOfMission : ∀ x, sent x → forHeirs x)
    (scope : ¬ hasPersonalCharge prince)
    : (forHeirs prince ∧ watchesPeople prince) ∧ ¬ (∀ x, sent x → hasPersonalCharge x) := by
  exact ⟨⟨endOfMission _ commission.1,commission.2⟩,fun rule => scope (rule _ commission.1)⟩

/-- ST I. 113.3, arg. 3 Who supplies the power?. -/
theorem two_offices_can_supply_assistance_to_the_guardian_without_either_becoming_the_guardians_personal_assignment
    (Agent : Type)
    (power virtue guard : Agent)
    (restrains worksWonder guardsPerson : Agent → Prop)
    (aids : Agent → Agent → Prop)
    (powers : restrains power ∧ aids power guard)
    (virtues : worksWonder virtue ∧ aids virtue guard)
    (assignment : guardsPerson guard ∧ ¬ guardsPerson power)
    (witness : power ≠ virtue)
    : (aids power guard ∧ aids virtue guard ∧ power ≠ virtue) ∧ ¬ (∀ x, aids x guard → guardsPerson x) := by
  exact ⟨⟨powers.2,virtues.2,witness⟩,fun rule => assignment.2 (rule _ powers.2)⟩

/-- ST I. 113.3, s. c. How the psalm names a messenger. -/
theorem applying_the_name_angel_to_the_lowest_order_does_not_make_every_bearer_of_the_general_name_a_member_of_that_order
    (Agent : Type)
    (lowest higher : Agent)
    (messenger inLast : Agent → Prop)
    (last : inLast lowest)
    (name : ∀ a, inLast a → messenger a)
    (high : messenger higher ∧ ¬ inLast higher)
    : (messenger lowest ∧ messenger higher ∧ lowest ≠ higher) ∧ ¬ (∀ a, messenger a → inLast a) := by
  exact ⟨⟨name _ last,high.1,fun eq => high.2 (eq ▸ last)⟩,fun rule => high.2 (rule _ high.1)⟩

/-- ST I. 113.3, co. Michael and the people. -/
theorem an_office_over_a_people_and_an_office_over_one_person_differ_even_when_the_people_include_that_person
    (Agent Charge : Type)
    (guardian prince : Agent)
    (individual people : Charge)
    (charge : Agent → Charge)
    (covers : Charge → Charge → Prop)
    (one : charge guardian = individual)
    (common : charge prince = people)
    (different : individual ≠ people)
    (member : covers people individual)
    : (guardian ≠ prince ∧ covers (charge prince) (charge guardian)) ∧ ¬ (∀ x y, covers (charge x) (charge y) → x = y) := by
  have ne := guardianship_of_one_person_and_of_a_people_have_different_scope Agent Charge guardian prince individual people charge one common different
  have c : covers (charge prince) (charge guardian) := by simpa only [one,common] using member
  exact ⟨⟨ne,c⟩,fun rule => ne (rule _ _ c).symm⟩

/-- ST I. 113.3, ad 1 Differences within the lowest order. -/
theorem distinct_personal_offices_and_unequal_honor_can_belong_to_two_guardians_classified_in_one_order
    (Agent Kind : Type)
    (high low : Agent)
    (rank office : Agent → Kind)
    (last : Kind)
    (honor : Agent → Nat)
    (first : rank high = last)
    (second : rank low = last)
    (distinction : office high ≠ office low)
    (precedence : honor low < honor high)
    : (rank high = rank low ∧ high ≠ low ∧ honor low < honor high) ∧ ¬ (∀ a b, rank a = rank b → office a = office b) := by
  have h := a_broad_classification_of_two_angels_can_be_correct_even_if_it_does_not_recover_each_members_proper_office Agent Kind high low rank office last first second distinction
  exact ⟨⟨h.1.1,h.1.2,precedence⟩,h.2⟩

/-- ST I. 113.3, ad 2 Common protection still serves persons. -/
theorem an_outward_minister_with_a_common_charge_is_a_counterexample_to_identifying_every_external_mission_with_personal_guardianship
    (Agent Person : Type)
    (envoy : Agent)
    (first second : Person)
    (sent : Agent → Prop)
    (benefits individual : Agent → Person → Prop)
    (service : sent envoy)
    (common : benefits envoy first ∧ benefits envoy second)
    (personal : ¬ individual envoy first)
    (distinct : first ≠ second)
    : (∃ a p q, sent a ∧ p ≠ q ∧ benefits a p ∧ benefits a q) ∧ ¬ (∀ a p, sent a → benefits a p → individual a p) := by
  exact ⟨⟨envoy,first,second,service,distinct,common⟩,fun rule => personal (rule _ _ service common.1)⟩

/-- ST I. 113.3, ad 3 A gift exercised through another. -/
theorem exercising_the_gift_associated_with_powers_can_leave_the_personal_guardian_in_a_different_order
    (Order Gift : Type)
    (powers last : Order)
    (restraint : Gift)
    (has namedFor executes : Order → Gift → Prop)
    (name : namedFor powers restraint)
    (shares : has last restraint)
    (different : last ≠ powers)
    (entrusted : ∀ o g, has o g → executes o g)
    : (namedFor powers restraint ∧ executes last restraint ∧ last ≠ powers) ∧ ¬ (∀ x, has x restraint → x = powers) ∧ ¬ (∀ x, executes x restraint → x = powers) := by
  have p := Lombard.a_gift_that_names_one_order_can_belong_to_another_order powers last restraint has namedFor name shares different
  have exec := entrusted _ _ shares
  exact ⟨⟨p.1,exec,different⟩,p.2,fun rule => different (rule _ exec)⟩

end Aquinas.Prima
