import Scholasticism.Aquinas.MoralPassionOrder

namespace Aquinas.MoralLove

/-- For sensory love the object is the good simply, prior to the difficulty
of attaining it. The faculties and passions are the ones divided in q. 23. -/
theorem sensitive_love_concupiscible :
    Aquinas.MoralPassions.objectOf .love = .good ∧
    Aquinas.MoralPassions.faculty .love = .concupiscible := by decide

/-- I-II.26.2. Before moving desire toward an absent good, the object effects a fittingness or complacency of appetite. -/
theorem love_as_first_affection
    {P G : Type}
    (complacent desiresAbsent receivesChange undergoes : P → G → Prop)
    (person : P)
    (g : G)
    (desire : desiresAbsent person g)
    (inclination : ∀ p x, desiresAbsent p x → complacent p x)
    (attraction : ∀ p x, complacent p x → receivesChange p x)
    (passion : ∀ p x, receivesChange p x → undergoes p x) :
    complacent person g ∧ undergoes person g := by
  have love := inclination person g desire
  exact ⟨love, passion person g (attraction person g love)⟩

/-- I-II.26.3. A sensory love in an animal is a counterexample to identifying all love with rational dilection. -/
theorem dilection_requires_choice
    {P : Type}
    (loves chooses dilection : P → Prop)
    (animal : P)
    (affection : loves animal)
    (brute : ¬ chooses animal)
    (election : ∀ p, dilection p → chooses p) :
    loves animal ∧ ¬ dilection animal := ⟨affection, fun d => brute (election animal d)⟩

/-- I-II.26.4. Willing a good to another distinguishes the desired good from the beneficiary loved in friendship. -/
theorem willing_good_for_another_has_two_terms
    {P G : Type}
    (willsFor : P → G → P → Prop)
    (asGood : P → G → Prop)
    (asBeneficiary : P → P → Prop)
    (lover friend : P)
    (gift : G)
    (benevolence : willsFor lover gift friend)
    (desired : ∀ p g q, willsFor p g q → asGood p g)
    (personal : ∀ p g q, willsFor p g q → asBeneficiary p q) :
    asGood lover gift ∧ asBeneficiary lover friend := ⟨desired lover gift friend benevolence, personal lover gift friend benevolence⟩

end Aquinas.MoralLove
