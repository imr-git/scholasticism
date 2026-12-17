import Scholasticism.Lombard.ThreeIncarnationAccountsArguments
import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.OneSubjectOfTheGospelPredicates

/-- III.2.3 arg. 1 and ad 1. Augustine speaks of what the one Son is in two respects and Leo contrasts miracles with suffering. The objector needs every distinct formal principle of a true attribution to have a distinct bearer. A miracle and an injury grounded in different natures of the same Christ refute that premise. -/
theorem different_principles_of_miracle_and_suffering_need_not_supply_different_agents {Event Nature Subject : Type}
    (miracle suffering : Event)
    (divine human : Nature)
    (word : Subject)
    (ground : Event → Nature)
    (subjectOf : Event → Subject)
    (miraculous : ground miracle = divine)
    (passible : ground suffering = human)
    (difference : divine ≠ human)
    (sameSon : subjectOf miracle = word ∧ subjectOf suffering = word) :
    (ground miracle ≠ ground suffering ∧ subjectOf miracle = subjectOf suffering) ∧ ¬ (∀ a b, ground a ≠ ground b → subjectOf a ≠ subjectOf b) := by
  have ne : ground miracle ≠ ground suffering := fun h => difference (miraculous.symm.trans (h.trans passible))
  have same := sameSon.1.trans sameSon.2.symm
  exact ⟨⟨ne,same⟩,fun distribute => distribute _ _ ne same⟩

/-- III.2.3 ad 1. Gregory of Nazianzus contrasts two natures of the same Christ with the personal distinction of Father and Son who have the same divine nature. The distinction can be expressed with two projections on the very same type of records. Swapping what is counted reverses which pair agrees. -/
theorem the_incarnate_and_the_trinitarian_uses_of_other_distinguish_different_arguments {Essence Person : Type}
    (father son : Person)
    (divine human : Essence)
    (persons : father ≠ son)
    (natures : divine ≠ human) :
    ((son, divine) ≠ (son, human) ∧ (father, divine) ≠ (son, divine)) ∧ ((son, divine).1 = (son, human).1 ∧ (father, divine).2 = (son, divine).2) := by
  refine ⟨⟨?_,?_⟩,rfl,rfl⟩
  · exact fun eq => natures (congrArg Prod.snd eq)
  · exact fun eq => persons (congrArg Prod.fst eq)

/-- III.2.3 s.c. and co., first reason. Damascene receives a single hypostasis for the two natures. Boethius determines the rational hypostasis as a person; Constantinople II excludes the introduction of an additional personal subsistence by the Incarnation. A rival who retains two distinct rational supposita therefore cannot retain one person. -/
theorem two_rational_hypostases_would_introduce_two_persons_into_the_confession {Hypostasis Person : Type}
    (word second : Hypostasis)
    (personOf : Hypostasis → Person)
    (subjectOf : Person → Hypostasis)
    (rational : Hypostasis → Prop)
    (recovers : ∀ h, rational h → subjectOf (personOf h) = h)
    (firstR : rational word)
    (secondR : rational second)
    (distinct : word ≠ second) :
    personOf word ≠ personOf second := by
  intro one
  exact distinct (Aquinas.PersonalUnion.one_person_excludes_two_rational_hypostases personOf subjectOf rational recovers firstR secondR one)

/-- III.2.3 co., second reason. In a two-subject model, equal honors and
    equal delegated authority still give no identification of subjects.
    Cyril’s third anathema excludes stopping at such a conjunction. -/
theorem common_dignity_and_authority_can_leave_two_subsistences :
    ∃ (honor authority : Bool → Unit), honor true = honor false ∧
      authority true = authority false ∧ (true : Bool) ≠ false :=
  ⟨fun _ => (),fun _ => (),rfl,rfl,Bool.noConfusion⟩

/-- III.2.3 co., third reason. The concrete hypostasis is the bearer of its works and properties. The Cyrilline reading assigns the same Son birth of the Virgin, suffering, crucifixion and burial. Transferring even one of these predicates exclusively to another human subject violates that assignment. -/
theorem assigning_the_passion_to_another_subject_divides_the_gospel_predications {Event Hypostasis : Type}
    (birth suffering cross burial : Event)
    (word : Hypostasis)
    (who : Event → Hypostasis)
    (earthly : Event → Prop)
    (gospel : earthly birth ∧ earthly suffering ∧ earthly cross ∧ earthly burial)
    (attribution : ∀ e, earthly e → who e = word) :
    (who birth = who burial ∧ who suffering = who cross) ∧ ¬ (∃ h, h ≠ word ∧ who suffering = h) := by
  have born := attribution _ gospel.1
  have suffered := attribution _ gospel.2.1
  have crucified := attribution _ gospel.2.2.1
  have buried := attribution _ gospel.2.2.2
  exact ⟨⟨born.trans buried.symm,suffered.trans crucified.symm⟩,fun ⟨h,ne,eq⟩ => ne (eq.symm.trans suffered)⟩

/-- III.2.3 arg. 2 and ad 2. The objector infers a separate hypostasis from body, soul and the concrete nature constituted of them. Boethius’s particular substance requires complete subsistence. A particular hand or foot belongs to the whole; Aquinas puts the subsistence of the complete human nature in the whole Christ. -/
theorem particularity_of_a_hand_or_of_the_assumed_humanity_does_not_give_separate_subsistence {Individual : Type}
    (hand humanity : Individual)
    (particular completeInItself inAnother hypostasis : Individual → Prop)
    (limb : particular hand ∧ inAnother hand)
    (assumed : particular humanity ∧ inAnother humanity)
    (whole : ∀ x, inAnother x → ¬ completeInItself x)
    (boethius : ∀ x, hypostasis x → completeInItself x) :
    (¬ hypostasis hand ∧ ¬ hypostasis humanity) ∧ ¬ (∀ x, particular x → hypostasis x) := by
  have excludes : ∀ x, inAnother x → ¬ hypostasis x := fun x other h => whole _ other (boethius _ h)
  exact ⟨⟨excludes _ limb.2,excludes _ assumed.2⟩,fun all => excludes _ limb.2 (all _ limb.1)⟩

/-- III.2.3 arg. 3 and ad 3. Dionysius says that the one above every order came within our nature. A singular subject is placed in a species on account of the form of the nature predicated of it. Classification through the assumed humanity leaves open whether the bearer falls under the species in himself. -/
theorem the_assumed_specific_form_classifies_the_one_who_bears_it {Nature Subject : Type}
    (word : Subject)
    (humanity : Nature)
    (hasAssumed : Subject → Nature → Prop)
    (humanForm : Nature → Prop)
    (accordingToHumanity byOwnHypostasis : Subject → Prop)
    (incarnate : hasAssumed word humanity)
    (species : humanForm humanity)
    (formRule : ∀ x n, hasAssumed x n → humanForm n → accordingToHumanity x)
    (transcendent : ¬ byOwnHypostasis word) :
    (accordingToHumanity word ∧ ¬ byOwnHypostasis word) ∧ ¬ (∀ x, accordingToHumanity x → byOwnHypostasis x) := by
  have human := formRule _ _ incarnate species
  exact ⟨⟨human,transcendent⟩,fun transfer => transcendent (transfer _ human)⟩

/-- III.2.3 arg. 1 and ad 1, compared with Lombard III.6.2. Enchiridion 38 supplies the reference of divine and human predication to the one Son, and 35 names his equality to the Father by the Word and inferiority in humanity. Distinct respects witness two natures without introducing another bearer. -/
theorem the_two_augustinian_passages_allow_different_comparisons_of_the_same_son {Nature Person : Type}
    (divine human : Nature)
    (son father : Person)
    (equalAs lessAs : Person → Person → Nature → Prop)
    (preachedSon : Nature → Person)
    (equality : equalAs son father divine)
    (humility : lessAs son father human)
    (strict : ∀ n, lessAs son father n → ¬ equalAs son father n)
    (oneSon : preachedSon divine = son ∧ preachedSon human = son) :
    (divine ≠ human ∧ preachedSon divine = preachedSon human) ∧ (∃ p, equalAs p father divine ∧ lessAs p father human) := by
  have respects := Lombard.the_sons_equality_and_inferiority_are_indexed_to_distinct_natures divine human son father equalAs lessAs equality humility strict
  exact ⟨⟨respects.1,oneSon.1.trans oneSon.2.symm⟩,respects.2⟩

end Aquinas.OneSubjectOfTheGospelPredicates
