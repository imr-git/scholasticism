import Scholasticism.Aquinas.ConcretePredication
import Scholasticism.Lombard.AdorationAndNaturalSonshipArguments

namespace Aquinas.TheManIndicatedAndTheGroundOfThePredicate

/-- III.16.11 co., arg. 3 and ad 3. Apply Lombard's distinction between
the man who is the Son and the ground of his sonship. The demonstrative
picks out this bearer, whereas the natural reading asks for a ground. -/
theorem this_man_can_be_divine_while_his_humanity_grounds_neither_deity_nor_eternal_sonship
    {Person Nature : Type} (thisMan son : Person) (human divine : Nature)
    (isHuman sonOfGod god : Person → Prop) (birth : Person → Nature → Prop)
    (groundsDeity : Nature → Prop) (points : thisMan = son)
    (humanity : isHuman son) (sonship : sonOfGod son) (origin : birth son divine)
    (uniqueOrigin : ∀ n, birth son n → n = divine) (eternal : god son)
    (uniqueGround : ∀ n, groundsDeity n → n = divine) (apart : human ≠ divine) :
    (∃ p, isHuman p ∧ sonOfGod p) ∧ god thisMan ∧
    ¬ groundsDeity human ∧ ¬ birth son human := by
  have lombard := Lombard.predicating_sonship_of_the_man_does_not_make_humanity_its_formal_ground
    son human divine sonOfGod isHuman birth humanity sonship origin uniqueOrigin apart
  have aquinas := Aquinas.ConcretePredication.deity_of_the_bearer_is_not_deity_by_human_nature
    human divine thisMan son god groundsDeity points eternal uniqueGround apart
  exact ⟨lombard.1, aquinas.1, aquinas.2, lombard.2.2⟩

/-- III.16.11 arg. 1 and ad 1. The receptive subject and the ground of
actuality can differ. A subject can receive the grace of union through
the humanity while the person is God through the divine nature. -/
theorem the_respect_that_receives_union_need_not_be_the_formal_ground_of_actual_deity
    {Respect : Type} (human divine : Respect) (receives grounds : Respect → Prop)
    (grace : receives human) (actual : grounds divine)
    (formal : ∀ r, grounds r → r = divine) (distinct : human ≠ divine) :
    (∃ r, receives r) ∧ (∃ r, grounds r) ∧ ¬ (∀ r, receives r → grounds r) :=
  ⟨⟨human, grace⟩, ⟨divine, actual⟩, fun all => distinct (formal human (all human grace))⟩

/-- III.16.11 arg. 2 and ad 2. One forgiveness can be attributed to the
Son of Man. A ministerial instrument and the source of authority have
different explanatory roles in this very same action. -/
theorem one_act_of_forgiveness_can_have_a_human_instrument_and_a_divine_principal
    {Nature Act : Type} (human divine : Nature) (pardoning : Act)
    (principal instrument : Nature → Act → Prop) (exercised : Act → Prop)
    (authority : principal divine pardoning) (ministry : instrument human pardoning)
    (union : ∀ a, principal divine a → instrument human a → exercised a)
    (onlyDivine : ∀ n a, principal n a → n = divine) (apart : human ≠ divine) :
    exercised pardoning ∧ ¬ principal human pardoning ∧
    ¬ (∀ n a, instrument n a → principal n a) := by
  have limit := fun h => apart (onlyDivine human pardoning h)
  exact ⟨union pardoning authority ministry, limit, fun all => limit (all human pardoning ministry)⟩

/-- III.16.11 s.c. A perfection following from human nature as such
would extend to every human bearer. An ordinary human witness refutes
that extension without refuting the divinity of this particular man. -/
theorem a_human_bearer_without_deity_refutes_deity_as_a_common_human_perfection
    {Person : Type} (christ neighbor : Person) (human god : Person → Prop)
    (assumed : human christ) (incarnate : god christ) (ordinary : human neighbor)
    (createdOnly : ¬ god neighbor) :
    (∃ p, human p ∧ god p) ∧ ¬ (∀ p, human p → god p) ∧ neighbor ≠ christ :=
  ⟨⟨christ, assumed, incarnate⟩, fun all => createdOnly (all neighbor ordinary),
    fun same => createdOnly (same ▸ incarnate)⟩

/-- III.16.12. A rational soul and human flesh account for genuine
humanity. Lombard excludes independent personhood of the soul. Aquinas
also denies that the humanity supplies a new personality, while the
subsistent bearer of that nature is indeed a person. -/
theorem confessing_a_rational_soul_and_a_personal_bearer_does_not_supply_a_second_personality
    {Being Nature : Type} (christ soul flesh : Being) (human : Nature)
    (constituted : Being → Being → Being → Prop) (bodily rational independent person trulyHuman : Being → Prop)
    (subsists : Being → Nature → Prop) (separate ownsPerson : Nature → Prop)
    (parts : constituted christ soul flesh) (reason : rational soul) (body : bodily flesh)
    (realHuman : ∀ p s f, constituted p s f → rational s → bodily f → trulyHuman p)
    (soulInUnion : ¬ independent soul) (complete : ∀ b, person b → independent b)
    (assumed : subsists christ human) (bearer : ∀ p, subsists p human → person p)
    (separateOrigin : ∀ n, ownsPerson n → separate n) (one : ¬ separate human) :
    (trulyHuman christ ∧ person christ) ∧ ¬ person soul ∧ ¬ ownsPerson human := by
  have constitution := Lombard.the_rational_soul_and_human_flesh_ground_a_true_human_confession_without_making_the_soul_a_second_person
    christ soul flesh constituted bodily rational independent person trulyHuman parts reason body realHuman soulInUnion complete
  have subsistence := Aquinas.ConcretePredication.subsisting_as_man_without_a_second_human_personality
    christ human subsists person separate ownsPerson assumed bearer separateOrigin one
  exact ⟨⟨constitution.1.1, subsistence.1⟩, constitution.2.1, subsistence.2.2⟩

/-- III.16.12 s.c. An independently originating temporal personality
and the eternal person would be distinct by the difference of origin.
Both cannot be personal bearers of this Christ under unity of person. -/
theorem an_additional_person_of_temporal_origin_is_excluded_by_unity_of_the_subject
    {Person : Type} (son : Person) (bears eternal : Person → Prop)
    (incarnate : bears son) (always : eternal son)
    (unique : ∀ p q, bears p → bears q → p = q) :
    ¬ (∃ p, bears p ∧ ¬ eternal p) := by
  rintro ⟨p, bearsP, began⟩
  exact began (unique p son bearsP incarnate ▸ always)

/-- III.16.12 arg. 3 and ad 3. Each substantive term in the objection
imports being a subject in its own right. A dependent nature cannot
acquire that ground by replacing 'person' with 'hypostasis' or 'supposit'. -/
theorem changing_the_substantive_name_does_not_give_a_dependent_nature_separate_subsistence
    {Nature Name : Type} (human : Nature) (person hypostasis supposit thing : Name)
    (signifies : Name → Nature → Prop) (separate : Nature → Prop)
    (substantive : ∀ n, n = person ∨ n = hypostasis ∨ n = supposit ∨ n = thing →
      ∀ x, signifies n x → separate x) (dependent : ¬ separate human) :
    ¬ signifies person human ∧ ¬ signifies hypostasis human ∧
    ¬ signifies supposit human ∧ ¬ signifies thing human :=
  ⟨fun h => dependent (substantive _ (Or.inl rfl) _ h),
   fun h => dependent (substantive _ (Or.inr (Or.inl rfl)) _ h),
   fun h => dependent (substantive _ (Or.inr (Or.inr (Or.inl rfl))) _ h),
   fun h => dependent (substantive _ (Or.inr (Or.inr (Or.inr rfl))) _ h)⟩

end Aquinas.TheManIndicatedAndTheGroundOfThePredicate
