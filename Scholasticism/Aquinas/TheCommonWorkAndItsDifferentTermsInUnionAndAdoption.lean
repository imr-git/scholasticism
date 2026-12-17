import Scholasticism.Lombard.HypostasisAndNatureArguments
import Scholasticism.Aquinas.AssumingPerson
import Scholasticism.Aquinas.AdoptionAndPredestination

namespace Aquinas.TheCommonWorkAndItsDifferentTermsInUnionAndAdoption

/-- III.3.4 arg. 1, s.c., co. and ad 1. Augustine Enchiridion 38 explicitly combines the common work forming the humanity with its relation to the Son alone. Dionysius II.6 distinguishes what belongs to the Word personally. Instantiate the common operation and exhibit the Father as a cooperating agent who does not assume to himself. -/
theorem augustines_undivided_work_can_form_the_humanity_with_a_single_personal_term :
    ∃ op : Aquinas.AssumingPerson.Person → Aquinas.AssumingPerson.Person → Unit → Prop,
      (∀ p, op p .son ()) ∧ (∀ p, Aquinas.AssumingPerson.takesToSelf op p () ↔ p = .son) ∧
      (∃ p, op p .son () ∧ ¬ Aquinas.AssumingPerson.takesToSelf op p ()) := by
  obtain ⟨op,shared,personal,father,limit⟩ := Aquinas.AssumingPerson.common_operation_entails_no_common_terminus
  exact ⟨op,fun p => (shared p _).2 rfl,personal,⟨.father,father,limit⟩⟩

/-- III.3.4 arg. 2 and ad 2. Damascene III.6 affirms the entirety of the divine nature in the hypostasis of the Word. Lombard III.5 transmits the passage. A proof that every divine perfection is present in the Word need not make the Father a personal term. -/
theorem the_whole_deity_of_the_word_and_the_complete_number_of_divine_persons_have_different_scopes {Essence Perfection Person : Type}
    (father son : Person)
    (deity : Essence)
    (possesses unitedHere : Person → Essence → Prop)
    (inDeity : Perfection → Prop)
    (possessesPerfection : Person → Perfection → Prop)
    (common : ∀ p, possesses p deity)
    (inWord : unitedHere son deity)
    (onlyWord : ∀ p, unitedHere p deity → p = son)
    (distinct : father ≠ son)
    (fullness : ∀ p x, possesses p deity → inDeity x → possessesPerfection p x) :
    (∀ x, inDeity x → possessesPerfection son x) ∧ (∃ p, possesses p deity ∧ unitedHere p deity) ∧ ¬ (∀ p, possesses p deity → unitedHere p deity) := by
  have nondistribution := Lombard.the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis father son deity possesses unitedHere common inWord onlyWord distinct
  exact ⟨fun x h => fullness _ x (common _) h,nondistribution⟩

/-- III.3.4 arg. 3 and ad 3, with III.23.2. A created adoptive effect is common to the three persons. Together with the separate premise specifying the term of hypostatic union this exhibits a person who acts in adoption without being personally incarnate. -/
theorem common_adoptive_action_and_a_unique_personal_union_can_belong_to_the_same_three_agents {Effect Person : Type}
    (father son spirit : Person)
    (adoption : Effect)
    (works : Person → Effect → Prop)
    (begets incarnate : Person → Prop)
    (sharedSon : works father = works son)
    (sharedSpirit : works father = works spirit)
    (createdEffect : works father adoption)
    (paternity : begets father)
    (filiation : ¬ begets son)
    (inWord : incarnate son)
    (personalTerm : ∀ p, incarnate p → p = son) :
    (works father adoption ∧ works son adoption ∧ works spirit adoption) ∧ incarnate son ∧ ¬ incarnate father := by
  have common := Aquinas.AdoptionAndPredestination.adoption_as_a_created_effect_is_common_to_the_three father son spirit adoption works begets sharedSon sharedSpirit createdEffect paternity filiation
  exact ⟨common.1,inWord,fun h => common.2 (personalTerm _ h)⟩

/-- III.3.4 arg. 3 and ad 3. Romans 14:3 speaks of God receiving a believer. Aquinas uses 2 Peter 1:4 to specify adoption as participation by likeness to divine goodness. A believer can participate by likeness and remain a distinct personal subject. -/
theorem participation_by_likeness_and_personal_union_explain_two_uses_of_receiving {Creature : Type}
    (believer : Creature)
    (received assimilated sharesGoodness hypostaticallyUnited : Creature → Prop)
    (reception : received believer)
    (adoptiveReading : ∀ c, received c → assimilated c)
    (sharedByLikeness : ∀ c, assimilated c → sharesGoodness c)
    (distinctSubject : ¬ hypostaticallyUnited believer) :
    (assimilated believer ∧ sharesGoodness believer) ∧ ¬ (∀ c, received c → hypostaticallyUnited c) := by
  have likeness := adoptiveReading _ reception
  exact ⟨⟨likeness,sharedByLikeness _ likeness⟩,fun law => distinctSubject (law _ reception)⟩

end Aquinas.TheCommonWorkAndItsDifferentTermsInUnionAndAdoption
