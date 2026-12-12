import Scholasticism.Aquinas.SacredDoctrine

namespace Aquinas.RevelationAndScience

/-- I.1.1 arg. 1 and ad 1. Sirach's restraint on inquiry by one's
    unaided power can hold together with assent to the very same claim
    once disclosed. The two permissions have distinct conditions. -/
theorem the_limit_on_unaided_inquiry_leaves_room_for_received_faith {C : Type}
    (c : C) (above disclosed seekUnaided receive : C → Prop) (transcends : above c)
    (restraint : ∀ x, above x → ¬ seekUnaided x) (given : disclosed c)
    (faith : ∀ x, disclosed x → receive x) : ¬ seekUnaided c ∧ receive c :=
  ⟨restraint c transcends, faith c given⟩

/-- I.1.1 arg. 2 and ad 2. The same conclusion about the earth is reached
    by a mathematical middle and a physical middle. Identity of subject
    matter cannot identify two disciplines specified by different middles. -/
theorem agreement_about_the_earth_leaves_two_kinds_of_demonstration {D M C : Type}
    (astronomy physics : D) (mathematical physical : M) (earthRound : C)
    (middle : D → M) (proves : D → C → Prop) (one : proves astronomy earthRound)
    (two : proves physics earthRound) (formalA : middle astronomy = mathematical)
    (formalP : middle physics = physical) (different : mathematical ≠ physical) :
    (∃ c, proves astronomy c ∧ proves physics c) ∧ astronomy ≠ physics :=
  ⟨⟨earthRound,one,two⟩,fun same => different (formalA.symm.trans ((congrArg middle same).trans formalP))⟩

/-- I.1.1 s.c. 2 Timothy 3 supplies the educational use of inspired Scripture.
    This establishes the usefulness of instruction beyond unaided philosophy.
    The necessity claim in the answer needs a further argument from the end. -/
theorem inspired_scripture_witnesses_useful_instruction_beyond_philosophy {T : Type}
    (scripture : T) (inspired useful natural : T → Prop) (testimony : inspired scripture)
    (teaching : ∀ x, inspired x → useful x) (origin : ∀ x, inspired x → ¬ natural x) :
    ∃ x, useful x ∧ ¬ natural x := ⟨scripture,teaching _ testimony,origin _ testimony⟩

/-- I.1.1 co., second argument. Even for a naturally knowable divine
    truth, a timely and reliable means of reaching every learner does not
    follow from the availability of a philosophical demonstration. -/
theorem natural_demonstrability_can_leave_a_learner_in_need_of_revelation {R C : Type}
    (p : C) (r : R) (demonstrable : C → Prop) (adequate natural revealed : R → C → Prop)
    (available : demonstrable p) (needed : adequate r p)
    (means : ∀ x c, adequate x c → natural x c ∨ revealed x c) (barrier : ¬ natural r p) :
    demonstrable p ∧ revealed r p ∧ ¬ (∀ x, natural x p) :=
  ⟨available, (means _ _ needed).resolve_left barrier, fun all => barrier (all r)⟩

/-- I.1.2 arg. 1 and ad 1. Apply the subalternation theorem in I.1.2.
    It yields a science even when one of its principles is not evident
    to the learner. This is a counterexample to the objection's universal premise. -/
theorem a_received_principle_need_not_be_self_evident_to_the_student {C : Type}
    (p : C) (principle evident revealed knownAbove : C → Prop) (science : Prop)
    (used : principle p) (notEvident : ¬ evident p)
    (given : ∀ x, principle x → revealed x) (source : ∀ x, revealed x → knownAbove x)
    (criterion : (∀ x, principle x → knownAbove x) → science) :
    science ∧ knownAbove p ∧ ¬ (∀ x, principle x → evident x) :=
  ⟨Aquinas.SacredDoctrine.science_from_received_principles principle revealed knownAbove science given source criterion,
    source _ (given _ used), fun all => notEvident (all _ used)⟩

/-- I.1.2 arg. 2 and ad 2. A report about a single patriarch may exemplify
    an act or identify an authoritative transmitter. Neither use turns
    the singular occurrence into the principal object of the science. -/
theorem using_particular_histories_need_not_make_them_principal {H : Type}
    (exemplar witness : H) (teaches authenticates included principal : H → Prop)
    (exampleOfLife : teaches exemplar) (lineOfWitness : authenticates witness)
    (use : ∀ x, teaches x ∨ authenticates x → included x) (secondary : ¬ principal exemplar) :
    included exemplar ∧ included witness ∧ ¬ (∀ x, included x → principal x) :=
  ⟨use _ (Or.inl exampleOfLife), use _ (Or.inr lineOfWitness),
    fun all => secondary (all _ (use _ (Or.inl exampleOfLife)))⟩

/-- I.1.2 s.c. Augustine attributes the nurture and defense of faith
    to a science. The exclusivity premise identifies which science he means. -/
theorem the_office_of_nurturing_faith_identifies_the_science {D : Type}
    (doctrine : D) (science sustainsFaith : D → Prop) (authority : ∃ d, science d ∧ sustainsFaith d)
    (proper : ∀ d, sustainsFaith d → d = doctrine) : science doctrine := by
  obtain ⟨d, sc, office⟩ := authority
  exact proper d office ▸ sc

/-- I.1.3 arg. 1 and ad 1. The creator is the primary object and a
    creature enters through its relation to him. The two still fall under
    one disclosed aspect without belonging to one genus of beings. -/
theorem ordered_reference_joins_creator_and_creature_under_one_formal_aspect {T A : Type}
    (god creature : T) (studied revealable : T → Prop) (aspect : T → A) (light : A)
    (toward : T → T → Prop) (sameGenus : T → T → Prop) (first : studied god)
    (relative : toward creature god) (reference : ∀ t, toward t god → studied t)
    (beyondGenus : ¬ sameGenus creature god) (scope : ∀ t, studied t → revealable t)
    (formal : ∀ t, revealable t → aspect t = light) :
    aspect creature = aspect god ∧ ¬ sameGenus creature god :=
  ⟨Aquinas.SacredDoctrine.unity_by_formal_object studied revealable aspect light scope formal
    creature god (reference _ relative) first, beyondGenus⟩

/-- I.1.3 arg. 2 and ad 2. The common sense takes the sensible as its
    object, including both sight and hearing; one higher power coexists
    with a genuine distinction between the two lower powers. -/
theorem a_common_power_can_extend_to_distinct_sensible_objects {T : Type}
    (colour sound : T) (visible audible sensible : T → Prop) (sight : visible colour)
    (hearing : audible sound) (apart : ¬ visible sound) (common : ∀ t, visible t ∨ audible t → sensible t) :
    sensible colour ∧ sensible sound ∧ colour ≠ sound :=
  ⟨common _ (Or.inl sight), common _ (Or.inr hearing), fun eq => apart (eq ▸ sight)⟩

/-- I.1.3 s.c. Aquinas takes the singular science of Wisdom 10:10 to refer
    to sacred doctrine. The theological identification is an explicit premise. -/
theorem the_singular_science_named_in_wisdom_has_one_referent {D : Type}
    (doctrine : D) (named : D → Prop) (given : named doctrine)
    (singular : ∀ a b, named a → named b → a = b) : ∀ d, named d ↔ d = doctrine :=
  fun d => ⟨fun h => singular d doctrine h given, fun eq => eq ▸ given⟩

/-- I.1.4. James directs hearers to act, and the law directs human deeds.
    Neither observation exhausts the subject matter or sets its last end:
    the objects include God, and action itself is directed to vision. -/
theorem directions_for_action_can_belong_to_a_primarily_contemplative_science {T : Type}
    (god deed : T) (studied producible : T → Prop) (orderedTo : T → T → Prop)
    (divineSubject : studied god) (unmade : ¬ producible god) (practical : studied deed)
    (humanWork : producible deed) (finality : orderedTo deed god) :
    (∃ t, studied t ∧ producible t ∧ orderedTo t god) ∧ ¬ (∀ t, studied t → producible t) :=
  ⟨⟨deed,practical,humanWork,finality⟩,fun all => unmade (all _ divineSubject)⟩

/-- I.1.5 arg. 1 and ad 1. Intrinsic certainty and the certainty accessible
    to a given intellect are two orders. The owl's relation to daylight
    illustrates how the orders can reverse. -/
theorem greater_certainty_in_itself_can_be_less_evident_to_us :
    ∃ intrinsic evident : Bool → Nat, intrinsic false < intrinsic true ∧ evident true < evident false :=
  ⟨fun high => if high then 1 else 0,fun high => if high then 0 else 1,by decide,by decide⟩

/-- I.1.5 arg. 2, s.c. and ad 2. A teacher may borrow a philosophical
    illustration for learners without receiving a revealed principle from it. -/
theorem using_an_illustration_does_not_transfer_the_source_of_principles {T W : Type}
    (exampleItem : T) (divine philosophy : W) (warrant : T → W) (illustrates principle : T → Prop)
    (borrowing : warrant exampleItem = philosophy) (aid : illustrates exampleItem)
    (source : ∀ p, principle p → warrant p = divine) (distinct : divine ≠ philosophy) :
    (∃ p, warrant p = philosophy ∧ illustrates p) ∧ ¬ (∃ p, principle p ∧ warrant p = philosophy) :=
  ⟨⟨exampleItem,borrowing,aid⟩,fun ⟨p,hp,hf⟩ => distinct ((source p hp).symm.trans hf)⟩

/-- I.1.5 s.c. and ad 2. The reading of the handmaids in Proverbs 9
    identifies an auxiliary whose work serves the end of a governing art.
    The ranking follows with an additional premise ordering arts by their ends. -/
theorem a_science_ordered_to_anothers_end_takes_a_subordinate_role {D E : Type}
    (auxiliary doctrine : D) (endOf : D → E) (serves : E → E → Prop) (governs : D → D → Prop)
    (handmaids : serves (endOf auxiliary) (endOf doctrine))
    (order : ∀ a b, serves (endOf a) (endOf b) → governs b a)
    (asymmetric : ∀ a b, governs a b → ¬ governs b a) :
    governs doctrine auxiliary ∧ ¬ governs auxiliary doctrine := by
  have h := order auxiliary doctrine handmaids
  exact ⟨h, asymmetric _ _ h⟩

end Aquinas.RevelationAndScience
