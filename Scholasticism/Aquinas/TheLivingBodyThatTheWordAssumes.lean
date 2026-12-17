import Scholasticism.Aquinas.PersonalUnion
import Scholasticism.Aquinas.TheIndividualHumanityOfTheWord

namespace Aquinas.TheLivingBodyThatTheWordAssumes

/-- III.2.5 s.c. The liturgical antiphon predicates an animated body of what the Word assumed from the Virgin. Given the definition that a body is animated through its union with a soul, the cited predicate supplies a witness to a real union. -/
theorem the_animated_body_sung_by_the_church_requires_a_soul_really_joined_to_it {Body Soul : Type}
    (body : Body)
    (animated assumed : Body → Prop)
    (informs : Soul → Body → Prop)
    (antiphon : assumed body ∧ animated body)
    (meaning : ∀ b, animated b → ∃ s, informs s b) :
    assumed body ∧ (∃ s, informs s body) ∧ ¬ (∀ s, ¬ informs s body) := by
  obtain ⟨s,h⟩ := meaning _ antiphon.2
  exact ⟨antiphon.1,⟨s,h⟩,fun none => none _ h⟩

/-- III.2.5 co. Aquinas reads Philippians 2:7 as consistent with Christ being human in the same specific sense as other people. A species-defining soul is the actuality of the bodily matter. Apply the account of animation to both instances of that one species. -/
theorem univocal_humanity_entails_the_same_formal_animation_in_christ_and_in_another_human {Body Person Soul : Type}
    (christ other : Person)
    (human : Person → Prop)
    (soul : Person → Soul)
    (body : Person → Body)
    (forms actuates joined : Soul → Body → Prop)
    (species : ∀ p, human p → forms (soul p) (body p))
    (act : ∀ s b, forms s b → actuates s b)
    (union : ∀ s b, actuates s b → joined s b)
    (confession : human christ)
    (otherHuman : human other) :
    joined (soul christ) (body christ) ∧ joined (soul other) (body other) := by
  have first := Aquinas.PersonalUnion.genuine_humanity_includes_animation human soul body forms actuates joined species act union confession
  exact ⟨first,union _ _ (act _ _ (species _ otherHuman))⟩

/-- III.2.5 arg. 1 and ad 1. In other human beings the composed nature exists in its own right. The objector transfers that conclusion to the case in which the human nature subsists in the Word. A formal completion and independent subsistence require distinct conditions. -/
theorem the_union_of_soul_and_body_need_not_constitute_an_independently_subsisting_person {Humanity : Type}
    (ordinary assumed : Humanity)
    (animated independent borneByWord freshPerson : Humanity → Prop)
    (ordinaryCase : animated ordinary ∧ independent ordinary)
    (christ : animated assumed ∧ borneByWord assumed)
    (subsistence : ∀ x, borneByWord x → ¬ independent x)
    (condition : ∀ x, freshPerson x → independent x) :
    (animated ordinary ∧ independent ordinary) ∧ (animated assumed ∧ ¬ freshPerson assumed) ∧ ¬ (∀ x, animated x → freshPerson x) := by
  have no := fun h => subsistence _ christ.2 (condition _ h)
  exact ⟨ordinaryCase,⟨christ.1,no⟩,fun generalize => no (generalize _ christ.1)⟩

/-- III.2.5 ad 1. Aquinas expressly returns to the sensitive principle in a brute and in a rational animal. Its greater rank in the latter does not require it to retain the independent species-completing role it has in the former. His analogy preserves the perfection of the assumed nature while locating its subsistence elsewhere. -/
theorem a_higher_completion_can_preserve_the_sensitive_power_without_a_second_ultimate_form {LivingKind : Type}
    (brute human : LivingKind)
    (sensitiveCompletes rationalCompletes : LivingKind → Prop)
    (rank : LivingKind → Nat)
    (sensitive : sensitiveCompletes brute)
    (rational : rationalCompletes human)
    (lastForm : ∀ k, rationalCompletes k → ¬ sensitiveCompletes k)
    (higher : rank brute < rank human) :
    (rank brute < rank human ∧ ¬ sensitiveCompletes human) ∧ ¬ (∀ a b, rank a < rank b → sensitiveCompletes a → sensitiveCompletes b) := by
  have h := Aquinas.TheIndividualHumanityOfTheWord.the_sensitive_power_can_rank_higher_where_it_does_not_complete_the_species brute human sensitiveCompletes rationalCompletes rank sensitive rational lastForm higher
  exact ⟨⟨higher,h.1⟩,h.2⟩

/-- III.2.5 arg. 2 and ad 2, first interpretation. An abstract account exists in consideration. Even a separately existing Platonic human without matter would lack the flesh and bones affirmed in Luke 24:39. If the assumption extended to every bearer, it would include other humans as well. Neither alternative gives the single concrete humanity assumed. -/
theorem the_flesh_and_bones_in_luke_exclude_a_merely_abstract_or_separate_object_of_assumption {Object : Type}
    (actual idea another : Object)
    (assumed fleshAndBones human merelyConceived : Object → Prop)
    (witness : assumed actual ∧ fleshAndBones actual)
    (thought : ∀ x, merelyConceived x → ¬ fleshAndBones x)
    (immaterial : ¬ fleshAndBones idea)
    (otherHuman : human another ∧ ¬ assumed another) :
    (actual ≠ idea ∧ ¬ merelyConceived actual) ∧ ¬ (∀ x, human x → assumed x) := by
  have different : actual ≠ idea := fun eq => immaterial (eq ▸ witness.2)
  exact ⟨⟨different,fun h => thought _ h witness.2⟩,fun all => otherHuman.2 (all _ otherHuman.1)⟩

/-- III.2.5 arg. 2 and ad 2, intended interpretation of Damascene. Christ and another person can instantiate the human species. Only one is both God and man in the hypostatic union. Thus calling humanity common does not introduce another Christ or a third species composed from humanity and divinity. -/
theorem excluding_a_common_kind_of_christ_does_not_remove_the_common_human_species {Person : Type}
    (christ other : Person)
    (human godAndMan : Person → Prop)
    (both : human christ ∧ human other)
    (unique : ∀ x, godAndMan x → x = christ)
    (christology : godAndMan christ)
    (otherPerson : other ≠ christ) :
    (human christ ∧ godAndMan christ ∧ human other ∧ ¬ godAndMan other) ∧ ¬ (∀ x, human x → godAndMan x) := by
  have only : ¬ godAndMan other := fun h => otherPerson (unique _ h)
  exact ⟨⟨both.1,christology,both.2,only⟩,fun all => only (all _ both.2)⟩

/-- III.2.5 arg. 3 and ad 3. The Word is the productive source of all life; a living body has its life formally through the soul. Giving the first cause all such efficient causality does not make it the bodily form and does not dispense with the form of this body. -/
theorem the_source_of_life_as_efficient_cause_and_the_soul_as_living_form_can_coexist {Body Principle : Type}
    (word soul : Principle)
    (body : Body)
    (living : Body → Prop)
    (efficient formal : Principle → Body → Prop)
    (lives : living body)
    (sourceOfLife : ∀ b, living b → efficient word b)
    (animation : formal soul body)
    (immaterial : ¬ formal word body) :
    (efficient word body ∧ formal soul body) ∧ ¬ (∀ p b, efficient p b → formal p b) := by
  have makesLive := sourceOfLife _ lives
  exact ⟨⟨makesLive,animation⟩,fun exchange => immaterial (exchange _ _ makesLive)⟩

end Aquinas.TheLivingBodyThatTheWordAssumes
