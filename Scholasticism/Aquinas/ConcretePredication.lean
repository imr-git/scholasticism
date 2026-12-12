import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.ConcretePredication

/-- A predicate begins to hold of a fixed subject between the two times under
    consideration. This definition is for the contrast in III.16.6–9. -/
def Begins (p : Bool → Prop) : Prop := ¬ p false ∧ p true

/-- III.16.1. A concrete term can stand for a bearer of the nature it
    signifies. Apply III.2.3 to obtain co-reference; real instantiation of
    each nature is supplied separately, so a mere likeness will not suffice. -/
theorem one_hypostasis_supports_both_concrete_names {H P : Type}
    (person : H → P) (bearer : P → H) (rational divine human : H → Prop)
    (recovers : ∀ h, rational h → bearer (person h) = h)
    (word man : H) (rword : rational word) (rman : rational man) (union : person word = person man)
    (deity : divine word) (humanity : human man) :
    word = man ∧ divine word ∧ human word := by
  have same := Aquinas.PersonalUnion.one_person_excludes_two_rational_hypostases
    person bearer rational recovers rword rman union
  exact ⟨same,deity,same ▸ humanity⟩

/-- III.16.2, ad 2. Conversion is true of this man. Its truth does not turn
    every bearer of a divine name, for instance the Father, into this man. -/
theorem converting_the_predication_preserves_its_subject {H : Type}
    (word father man : H) (human divine : H → Prop) (same : word = man)
    (incarnate : human word) (deity : divine word) (another : father ≠ word) :
    human man ∧ divine man ∧ man ≠ father :=
  ⟨same ▸ incarnate,same ▸ deity,fun h => another (same.trans h).symm⟩

/-- III.16.3. Denominative lordship by participation cannot replace the
    essential lordship of the person named by "this man". -/
theorem essential_lordship_excludes_a_merely_participated_title {P : Type}
    (man son : P) (lord merelyParticipates : P → Prop) (same : man = son)
    (natural : lord son) (derivative : ∀ p, merelyParticipates p → ¬ lord p) :
    lord man ∧ ¬ merelyParticipates man := by
  have essential : lord man := same ▸ natural
  exact ⟨essential,fun borrowed => derivative man borrowed essential⟩

/-- III.16.4. What is said according to a nature can be predicated of the
    same person under either concrete designation. Its *respect* is held
    fixed when changing the name of the subject. -/
theorem communication_of_idioms_preserves_the_respect {H N A : Type}
    (word man : H) (divine human : N) (born eternal : A)
    (ground : H → N → A → Prop) (same : word = man)
    (birth : ground man human born) (eternity : ground word divine eternal) :
    ground word human born ∧ ground man divine eternal :=
  ⟨same ▸ birth,same ▸ eternity⟩

/-- III.16.5. Personal predication of an attribute grounded in humanity
    need not put that same attribute in divinity considered abstractly. -/
theorem an_exclusive_property_does_not_pass_between_abstract_natures {H N : Type}
    (son : H) (human divine : N) (inNature : N → Prop) (grounded : H → N → Prop)
    (accordingToHumanity : grounded son human) (proper : ∀ n, inNature n → n = human)
    (distinct : divine ≠ human) : (∃ n, grounded son n) ∧ ¬ inNature divine :=
  ⟨⟨human,accordingToHumanity⟩,fun h => distinct (proper divine h)⟩

/-- III.16.6. An already existing subject can newly bear a predicate.
    The identity of the person is held fixed at the two comparison times. -/
theorem becoming_human_presupposes_no_beginning_of_the_subject
    (existsAt human : Bool → Prop) (eternal : ∀ t, existsAt t)
    (before : ¬ human false) (assumption : human true) : Begins human ∧ ¬ Begins existsAt :=
  ⟨⟨before,assumption⟩,fun h => h.1 (eternal false)⟩

/-- III.16.7. Qualification of the composition gives a true reading in
    both directions: the conjunction begins to hold. Reading "became God"
    of the indicated person instead would require deity to begin. -/
theorem beginning_of_a_conjunction_and_beginning_of_deity_differ
    (human divine : Bool → Prop) (forever : ∀ t, divine t) (newHuman : Begins human) :
    Begins (fun t => human t ∧ divine t) ∧ Begins (fun t => divine t ∧ human t) ∧ ¬ Begins divine :=
  ⟨⟨fun h => newHuman.1 h.1,newHuman.2,forever true⟩,
    ⟨fun h => newHuman.1 h.2,forever true,newHuman.2⟩,fun h => h.1 (forever false)⟩

/-- III.16.8. An unqualified word can leave competing readings available.
    If both require assent for unambiguous assertion, a term true according
    to the humanity but false according to the eternal person needs qualification. -/
theorem qualification_removes_a_false_reading {Reading : Type}
    (human personal : Reading) (available trueOf : Reading → Prop)
    (live : available personal) (createdHumanity : trueOf human) (uncreated : ¬ trueOf personal) :
    trueOf human ∧ ¬ (∀ r, available r → trueOf r) :=
  ⟨createdHumanity,fun all => uncreated (all personal live)⟩

/-- III.16.9. Apply the distinction of III.16.6 to the command of
    reference "this man": the denoted person already exists at the first time. -/
theorem this_man_names_the_person_who_already_existed {H : Type}
    (referent son : H) (existsAt human : H → Bool → Prop) (points : referent = son)
    (eternal : ∀ t, existsAt son t) (before : ¬ human son false) (incarnate : human son true) :
    Begins (human referent) ∧ ¬ Begins (existsAt referent) := by
  subst referent
  exact becoming_human_presupposes_no_beginning_of_the_subject (existsAt son) (human son) eternal before incarnate

/-- III.16.10–12. The reduplicative phrase can designate a formal ground
    or the personal bearer. The following articles test those readings. -/
inductive Respect where | nature | person

/-- III.16.10. Creation in respect of the assumed nature and eternality in
    respect of the personal bearer give opposite truth values under the two readings. -/
theorem created_as_to_humanity_and_uncreated_as_to_person {N H : Type}
    (nature : N) (subject : H) (createdNature : N → Prop) (createdSubject : H → Prop)
    (made : createdNature nature) (eternal : ¬ createdSubject subject) :
    ∃ reads : Respect → Prop, reads .nature ∧ ¬ reads .person ∧
      (reads .nature ↔ createdNature nature) ∧ (reads .person ↔ createdSubject subject) :=
  ⟨fun r => match r with | .nature => createdNature nature | .person => createdSubject subject,
    made,eternal,Iff.rfl,Iff.rfl⟩

/-- III.16.11. Personal truth that this man is God does not identify
    humanity as the formal ground of deity. -/
theorem deity_of_the_bearer_is_not_deity_by_human_nature {N H : Type}
    (human divine : N) (man son : H) (god : H → Prop) (groundsDeity : N → Prop)
    (one : man = son) (eternal : god son) (proper : ∀ n, groundsDeity n → n = divine)
    (two : human ≠ divine) : god man ∧ ¬ groundsDeity human :=
  ⟨one ▸ eternal,fun h => two (proper human h)⟩

/-- III.16.12. Being the bearer of humanity is enough for true personal
    predication. A second personality owing to a separately subsisting
    humanity would require something stronger. -/
theorem subsisting_as_man_without_a_second_human_personality {H N : Type}
    (son : H) (human : N) (subsists : H → N → Prop) (person : H → Prop)
    (separate ownsPerson : N → Prop) (assumed : subsists son human)
    (rationalBearer : ∀ p, subsists p human → person p)
    (properPerson : ∀ n, ownsPerson n → separate n) (union : ¬ separate human) :
    person son ∧ (∃ p, person p ∧ subsists p human) ∧ ¬ ownsPerson human := by
  have personal := rationalBearer son assumed
  exact ⟨personal,⟨son,personal,assumed⟩,fun h => union (properPerson human h)⟩

/-- III.16.1. A relation of honor or affection between two subjects does
    not suffice for proper cross-predication of the terms naming them. -/
theorem a_relation_between_bearers_does_not_give_coreference :
    ∃ (divine human : Bool → Prop) (joined : Bool → Bool → Prop),
      divine false ∧ human true ∧ joined false true ∧ ¬ (∃ p, divine p ∧ human p) :=
  ⟨fun p => p = false,fun p => p = true,fun _ _ => True,rfl,rfl,True.intro,
    fun ⟨_,a,b⟩ => Bool.noConfusion (a.symm.trans b)⟩

/-- III.16.9 ad 2. Aquinas's change of colour. Although white always
    entails coloured, it can begin to be white having already been coloured. -/
theorem beginning_a_specific_predicate_does_not_begin_its_genus :
    ∃ white coloured : Bool → Prop, (∀ t, white t → coloured t) ∧ Begins white ∧ ¬ Begins coloured :=
  ⟨fun t => t = true,fun _ => True,fun _ _ => True.intro,
    ⟨Bool.noConfusion,rfl⟩,fun h => h.1 True.intro⟩

/-- III.16.12 ad 2. Numerical individuality of a part does not make it a
    complete subsistent person. The hand belongs to a subject distinct from it. -/
theorem an_individual_part_need_not_be_a_separately_subsistent_person
    {E : Type} (hand owner : E) (individual separate person : E → Prop) (partOf : E → E → Prop)
    (thisHand : individual hand) (part : partOf hand owner)
    (depends : ∀ p q, partOf p q → ¬ separate p)
    (subsistent : ∀ e, person e → separate e) :
    individual hand ∧ ¬ person hand := ⟨thisHand,fun h => depends hand owner part (subsistent hand h)⟩

/-- III.16.1 ad 2. Sharing one nature does not identify the Father with
    the Son. Conversely, the single bearer of the Incarnation is compatible
    with two distinct natures. Neither count transfers across relations. -/
theorem a_common_nature_does_not_identify_the_persons {P N : Type}
    (father son : P) (divine human : N) (has : P → N → Prop)
    (fatherDivine : has father divine) (sonDivine : has son divine) (incarnate : has son human)
    (distinctPersons : father ≠ son) (distinctNatures : divine ≠ human) :
    (∃ n p q, has p n ∧ has q n ∧ p ≠ q) ∧ (∃ p n m, has p n ∧ has p m ∧ n ≠ m) :=
  ⟨⟨divine,father,son,fatherDivine,sonDivine,distinctPersons⟩,
    ⟨son,divine,human,sonDivine,incarnate,distinctNatures⟩⟩

end Aquinas.ConcretePredication
