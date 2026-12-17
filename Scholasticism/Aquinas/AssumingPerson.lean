import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.AssumingPerson

inductive Person where | father | son | spirit
  deriving DecidableEq

/-- III.3.1–2. Distinguish effecting an assumption for a person from taking
    the assumed nature to oneself. Only in the latter is the acting person
    also the personal terminus. -/
def takesToSelf {Nature : Type} (effects : Person → Person → Nature → Prop)
    (p : Person) (n : Nature) : Prop := effects p p n

theorem differing_personal_roles {Nature : Type} (effects : Person → Person → Nature → Prop)
    (nature : Nature) (common : ∀ agent, effects agent .son nature)
    (terminus : ∀ agent p, effects agent p nature → p = .son) :
    (∀ p, takesToSelf effects p nature ↔ p = .son) ∧
      (effects .father .son nature ∧ ¬ takesToSelf effects .father nature) := by
  have onlySon : ∀ p, takesToSelf effects p nature ↔ p = .son := by
    intro p
    constructor
    · exact terminus p p
    · rintro rfl
      exact common .son
  exact ⟨onlySon, common .father, fun h => Person.noConfusion ((onlySon .father).mp h)⟩

/-- III.3.1 with III.2.2. A divine action terminating in the agent's own
    person makes the humanity his, without inserting it into the specific
    account of his divinity. -/
theorem personal_term_of_the_assumption {Nature : Type} (n : Nature) (p : Person)
    (effects : Person → Person → Nature → Prop) (assumed inSupposit intrinsic : Nature → Person → Prop)
    (self : takesToSelf effects p n) (term : ∀ agent target v, effects agent target v → assumed v target)
    (belongs : ∀ v who, assumed v who → inSupposit v who) (divinity : ¬ intrinsic n p) :
    inSupposit n p ∧ ¬ intrinsic n p :=
  Aquinas.PersonalUnion.humanity_belongs_to_the_person n p assumed inSupposit intrinsic
    (term p p n self) belongs divinity

/-- III.3.2, ad 2. A predicate dependent on a personal terminus need not be
    inherited by every person who acts by the common divine nature. -/
theorem predication_through_the_person_is_not_distribution :
    ∃ (effects : Person → Person → Unit → Prop),
      (∀ agent, effects agent .son ()) ∧ takesToSelf effects .son () ∧
      ¬ (∀ agent, takesToSelf effects agent ()) :=
  ⟨fun _ receiving _ => receiving = .son, fun _ => rfl, rfl,
    fun all => Person.noConfusion (all .father)⟩

/-- III.3.3. A thinker may attend to subsistence and power without attending
    to distinguishing relations. In reality no surviving subject here has
    had a constitutive personal relation removed. The distinction is between
    abstraction and a real separation. -/
theorem attending_selectively_does_not_remove_a_relation :
    ∃ (real attends : Bool → Prop),
      real false ∧ real true ∧ attends false ∧ ¬ attends true ∧
      (∀ aspect, attends aspect → real aspect) ∧
      ¬ (∀ aspect, ¬ attends aspect → ¬ real aspect) :=
  ⟨fun _ => True, fun aspect => aspect = false, True.intro, True.intro, rfl,
    Bool.noConfusion, fun _ _ => True.intro, fun removes => removes true Bool.noConfusion True.intro⟩

/-- III.3.4. The three persons can perform precisely the same work while
    one alone assumes to himself. This instantiates the principle of a. 1
    in a single explicitly interpreted operation. -/
theorem common_operation_entails_no_common_terminus :
    ∃ effects : Person → Person → Unit → Prop,
      (∀ agent target, effects agent target () ↔ target = .son) ∧
      (∀ p, takesToSelf effects p () ↔ p = .son) ∧
      effects .father .son () ∧ ¬ takesToSelf effects .father () := by
  let effects : Person → Person → Unit → Prop := fun _ terminus _ => terminus = .son
  have roles := differing_personal_roles effects () (fun _ => rfl) (fun _ _ h => h)
  exact ⟨effects, fun _ _ => Iff.rfl, roles⟩

/-- III.3.5. Aquinas's appeal to equal power must concern possible termini,
    not just cooperation by all agents in producing one actual union.
    If divine power can direct the act to any admissible person, each can
    be the assuming person in some possible order. -/
theorem each_person_can_be_the_terminus {Order Nature : Type} (nature : Nature)
    (effects : Order → Person → Person → Nature → Prop) (permitted : Order → Prop)
    (personal : Person → Prop) (commonCharacter : ∀ p, personal p)
    (indifference : ∀ p, personal p → ∃ w, permitted w ∧ ∀ agent, effects w agent p nature) :
    ∀ p, ∃ w, permitted w ∧ takesToSelf (effects w) p nature := by
  intro p
  obtain ⟨w, permittedOrder, produces⟩ := indifference p (commonCharacter p)
  exact ⟨w, permittedOrder, produces p⟩

/-- III.3.6. Numerical identity of a shared nature does not force numerical
    identity of its bearers. If a human hypostasis, rather than a nature,
    were personally identical with both bearers, transitivity would identify
    them. The example is counterfactual. -/
theorem three_bearers_one_nature_not_one_hypostasis :
    (∃ held : Person → Unit → Prop, ∀ p, held p ()) ∧
      ¬ ∃ individual : Person, individual = .father ∧ individual = .son := by
  refine ⟨⟨fun _ _ => True, fun _ => True.intro⟩, ?_⟩
  rintro ⟨_, hf, hs⟩
  exact Person.noConfusion (hf.symm.trans hs)

/-- III.3.7. On the principle-of-power argument, inability to add any
    numerically different nature would bound the possible set by the
    singleton already assumed. Identify explicitly the unbounded-power
    premise needed to reject that restriction. -/
theorem one_assumed_nature_does_not_exhaust_power {Nature Order : Type}
    (first : Nature) (already : Order → Nature → Prop) (admissible : Order → Prop)
    (actual : Order) (given : admissible actual ∧ already actual first)
    (canExtend : ∀ w n, admissible w → already w n →
      ∃ v m, admissible v ∧ already v n ∧ already v m ∧ m ≠ n) :
    ¬ (∀ w, admissible w → already w first → ∀ n, already w n → n = first) := by
  obtain ⟨v, m, ok, keeps, further, other⟩ := canExtend actual first given.1 given.2
  exact fun unique => other (unique v ok keeps m further)

/-- III.3.8. The exemplar of the original creation is also a fitting
    principle of repair. Knowledge of what was made provides a common
    form for the making and the restoration, as in the example of the
    artisan repairing a damaged work. -/
theorem the_form_of_making_can_guide_restoration {Concept Work : Type}
    (word : Concept) (work : Work) (madeBy normForRepair : Work → Concept → Prop)
    (repairs : Concept → Work → Prop) (damaged : Work → Prop)
    (original : madeBy work word) (loss : damaged work)
    (exemplar : ∀ w c, madeBy w c → normForRepair w c)
    (restoration : ∀ c w, normForRepair w c → damaged w → repairs c w) :
    normForRepair work word ∧ repairs word work :=
  ⟨exemplar work word original, restoration word work (exemplar work word original) loss⟩

/-- III.3.8, Romans 8. The natural Son is a fitting exemplar for the
    end of adoption. The relation of likeness supports an inheritance of
    adopted children without making each child the natural Son. -/
theorem filiation_as_the_pattern_for_adoption {Child : Type}
    (ordained conformed adopted heir : Child → Prop)
    (pattern : ∀ c, ordained c → conformed c)
    (adoption : ∀ c, conformed c → adopted c)
    (inheritance : ∀ c, adopted c → heir c) :
    ∀ c, ordained c → adopted c ∧ heir c := by
  intro c hc
  have child := adoption c (pattern c hc)
  exact ⟨child, inheritance c child⟩

end Aquinas.AssumingPerson
