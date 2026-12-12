import Scholasticism.Aquinas.MoralPenalDebt
import Scholasticism.Aquinas.OperationAndMerit

namespace Aquinas.PriesthoodOfChrist

/-- III.22.1. The priest's two offices are distinguished by direction:
    the gifts of God reach the people and the people's prayers or offerings
    are presented to God. The argument identifies both in a single mediator. -/
theorem the_two_directions_of_priestly_mediation {P : Type}
    (christ god people : P) (mediates : P → P → P → Prop) (priest : P → Prop)
    (gifts : mediates christ god people) (reconciliation : mediates christ people god)
    (office : ∀ p, mediates p god people → mediates p people god → priest p) (distinct : god ≠ people) :
    priest christ ∧ (god,people) ≠ (people,god) :=
  ⟨office _ gifts reconciliation, fun same => distinct (congrArg Prod.fst same)⟩

/-- III.22.2. The three ends of the perfect offering are remission,
    preservation of grace, and perfected union. Their assignments correspond
    to the sin offering, peace offering, and holocaust respectively. -/
inductive SacrificialEnd where | remission | peace | union
  deriving DecidableEq

theorem one_offering_serves_each_of_the_three_sacrificial_ends {O : Type}
    (offering : O) (serves : O → SacrificialEnd → Prop)
    (pardon : serves offering .remission) (savingGrace : serves offering .peace)
    (glory : serves offering .union) : ∀ e, serves offering e := by
  intro e
  cases e <;> assumption

/-- III.22.2 ad 1–2. Distinct agents can intend different ends with
    respect to the same historical event. Voluntary self-offering belongs
    to the sufferer; the intentions of the other agents are separately judged. -/
theorem sharing_an_event_does_not_share_the_offering_intention :
    ∃ (involved offers : Bool → Unit → Prop), involved false () ∧ involved true () ∧
      offers true () ∧ ¬ offers false () :=
  ⟨fun _ _ => True, fun p _ => p = true, True.intro, True.intro, rfl, Bool.noConfusion⟩

/-- III.22.3. The distinction in I-II.87.6 shows why remission of guilt
    does not yet settle the question of penal debt. Christ's satisfaction
    is the additional ground for the discharge of what would remain due. -/
theorem full_expiation_addresses_both_stain_and_debt {P : Type}
    (p : P) (returned guilt due requiresSatisfaction discharged : P → Prop)
    (grace : returned p) (remission : ∀ x, returned x → ¬ guilt x)
    (debt : due p) (order : ∀ x, due x → requiresSatisfaction x)
    (sacrifice : ∀ x, requiresSatisfaction x → discharged x) :
    ¬ guilt p ∧ discharged p := by
  obtain ⟨forgiven, owed⟩ := Aquinas.MoralPenalDebt.forgiveness_can_leave_a_debt_of_satisfaction
    returned guilt due requiresSatisfaction p grace remission debt order
  exact ⟨forgiven,sacrifice p owed⟩

/-- III.22.3 ad 2. A commemoration points to an offering already made.
    Multiple commemorations can refer to precisely one original offering. -/
theorem repeated_commemoration_can_refer_to_one_sacrifice :
    ∃ commemorates : Bool → Unit → Prop, (∀ t, commemorates t ()) ∧
      (∃ s, (∀ t, commemorates t s) ∧ ∀ x, (∀ t, commemorates t x) → x = s) :=
  ⟨fun _ _ => True, fun _ => True.intro, ⟨(),fun _ => True.intro,fun x _ => Subsingleton.elim x ()⟩⟩

/-- III.22.4. Direct access excludes dependence on a further priestly
    mediator in this order; this is consistent with mediating for others. -/
theorem mediating_for_another_does_not_imply_needing_a_mediator {P : Type}
    (christ disciple : P) (direct benefits needs : P → Prop) (mediates : P → P → Prop)
    (access : direct christ) (need : ∀ p, needs p → ¬ direct p)
    (work : mediates christ disciple) (fruit : ∀ p q, mediates p q → benefits q) :
    ¬ needs christ ∧ benefits disciple := ⟨fun h => need _ h access, fruit _ _ work⟩

/-- III.22.4 ad 1–2. Christ can benefit from his charity without needing
    his own expiatory sacrifice for personal guilt. This applies III.19.3's
    distinction of the bodily reward and goods already possessed. -/
theorem the_reward_of_devotion_is_distinct_from_personal_expiation {A G T : Type}
    (act : A) (body prior : G) (freeWork : A → Prop) (assigned merit : A → G → Prop)
    (has : T → G → Prop) (obedient : freeWork act) (ordinance : assigned act body)
    (justice : ∀ a g, freeWork a → assigned a g → merit a g)
    (future : ∀ a g, merit a g → ∃ t, ¬ has t g) (fromBeginning : ∀ t, has t prior)
    (needsExpiation guilty : Prop) (condition : needsExpiation → guilty) (innocent : ¬ guilty) :
    merit act body ∧ ¬ merit act prior ∧ ¬ needsExpiation := by
  obtain ⟨reward,priorGift,_⟩ := Aquinas.OperationAndMerit.bodily_glory_can_be_merited_alongside_an_unmerited_good
    act body prior freeWork assigned merit has obedient ordinance justice future fromBeginning
  exact ⟨reward,priorGift, fun h => innocent (condition h)⟩

/-- III.22.5. A single temporal oblation can consummate a sacrifice with
    enduring effects. The witness distinguishes the duration of an act from
    the duration of the good attained through it. -/
theorem an_oblation_once_made_can_have_an_enduring_consummation :
    ∃ (offered attains : Nat → Prop), (∃ t, offered t ∧ ∀ u, offered u → u = t) ∧ (∀ t, 0 < t → attains t) ∧
      ¬ offered 1 ∧ attains 1 :=
  ⟨fun t => t = 0, fun t => 0 < t, ⟨0,rfl,fun _ h => h⟩,
    fun _ h => h, by decide, by decide⟩

/-- III.22.6. In the typological argument of Hebrews 7, Abraham's tithe
    represents his descendants. Given the interpretive rule about the
    tithe, it locates the priest receiving it above the Levitical office. -/
theorem the_tithe_figures_precedence_over_the_levitical_priesthood {P : Type}
    (abraham levi melchizedek : P) (tithes descends figuredTithe precedes : P → P → Prop)
    (payment : tithes abraham melchizedek) (line : descends levi abraham)
    (solidarity : ∀ x p r, descends x p → tithes p r → figuredTithe x r)
    (order : ∀ p r, figuredTithe p r → precedes r p) :
    figuredTithe levi melchizedek ∧ precedes melchizedek levi := by
  have given := solidarity _ _ _ line payment
  exact ⟨given,order _ _ given⟩

/-- III.22.6 ad 3. Scriptural silence about a genealogy can signify the
    Son's eternity without implying the historical figure lacked parents. -/
theorem an_unrecorded_genealogy_need_not_be_absent :
    ∃ (hasParent recordsParent : Unit → Prop),
      hasParent () ∧ ¬ recordsParent () ∧ (∀ p, recordsParent p → hasParent p) :=
  ⟨fun _ => True, fun _ => False, True.intro, id, fun _ _ => True.intro⟩

end Aquinas.PriesthoodOfChrist
