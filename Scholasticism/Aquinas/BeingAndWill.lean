import Scholasticism.Aquinas.ConcretePredication
import Scholasticism.Aquinas.RationalChoice

namespace Aquinas.BeingAndWill

/-- III.17.1. Projecting two concrete designations onto their referent
    yields just the one subject; projecting onto the natures yields two.
    The conclusion counts all designations in the specified pair. -/
theorem two_names_and_two_natures_can_designate_exactly_one_subject {H N : Type}
    (word man : H) (divine human : N) (same : word = man) (different : divine ≠ human) :
    (∃ p, (∀ q, q = word ∨ q = man ↔ q = p)) ∧
      ¬ (∃ n, ∀ m, m = divine ∨ m = human ↔ m = n) := by
  constructor
  · exact ⟨man,fun q => ⟨fun h => h.elim (fun e => e.trans same) id,Or.inr⟩⟩
  · rintro ⟨n, only⟩
    exact different (((only divine).1 (Or.inl rfl)).trans (((only human).1 (Or.inr rfl)).symm))

/-- III.17.2. A new personal relation to an assumed nature does not require
    a second personal act of being. Among the two grounds for concrete
    predication the bearer and the act belonging to it are both unique. -/
theorem a_new_relation_to_humanity_preserves_personal_being {H B : Type}
    (son : H) (being : H → B) (existsAt human : H → Bool → Prop)
    (eternal : ∀ t, existsAt son t) (before : ¬ human son false) (assumed : human son true) :
    Aquinas.ConcretePredication.Begins (human son) ∧ ¬ Aquinas.ConcretePredication.Begins (existsAt son) ∧
      ∀ a b, a = being son → b = being son → a = b := by
  obtain ⟨newRelation, existing⟩ := Aquinas.ConcretePredication.becoming_human_presupposes_no_beginning_of_the_subject
    (existsAt son) (human son) eternal before assumed
  exact ⟨newRelation,existing,fun _ _ ha hb => ha.trans hb.symm⟩

/-- III.17.2. The secondary predicates "white" and "musical" can multiply
    without multiplying the bearer. This is an example about accidents,
    distinct from the personal manner of assuming the humanity. -/
theorem being_qualified_in_several_ways_does_not_multiply_the_subject :
    ∃ (qualifies : Unit → Bool → Prop), qualifies () true ∧ qualifies () false ∧
      (∀ p q, qualifies p true → qualifies q false → p = q) :=
  ⟨fun _ _ => True,True.intro,True.intro,fun p q _ _ => Subsingleton.elim p q⟩

/-- III.18.1. A complete rational human nature requires a will proper to
    it. Retaining divine willing supplies a second natural power. The
    incompatibility premise concerns the provenance of the power. -/
theorem the_two_natures_require_distinct_natural_wills {N W : Type}
    (human divine : N) (belongs : W → N → Prop) (intact : N → Prop)
    (humanity : intact human) (deity : intact divine) (requiresWill : ∀ n, intact n → ∃ w, belongs w n)
    (proper : ∀ w a b, belongs w a → belongs w b → a = b) (distinct : human ≠ divine) :
    ∃ h d, belongs h human ∧ belongs d divine ∧ h ≠ d := by
  obtain ⟨h, hh⟩ := requiresWill human humanity
  obtain ⟨d, hd⟩ := requiresWill divine deity
  exact ⟨h,d,hh,hd,fun same => distinct (proper d human divine (same ▸ hh) hd)⟩

/-- III.18.2. Sensitive appetite belongs to complete human animality.
    Its capacity to obey reason explains why the term will can be
    applied by participation without identifying the rational faculty with it. -/
theorem sensitive_appetite_is_called_will_by_participation {F : Type}
    (sense reason : F) (sensitive rational participates : F → Prop) (obeys : F → F → Prop)
    (sensation : sensitive sense) (rationalWill : rational reason) (directed : obeys sense reason)
    (share : ∀ s r, obeys s r → rational r → participates s)
    (powers : ∀ f, sensitive f → ¬ rational f) : participates sense ∧ sense ≠ reason :=
  ⟨share sense reason directed rationalWill,fun same => powers sense sensation (same ▸ rationalWill)⟩

/-- III.18.3. Reuse I.83.4 on the one appetitive power. Distinct simple
    and discursive cognitive partners distinguish the corresponding
    acts of willing an end and choosing a means. -/
theorem different_acts_of_will_in_the_same_rational_power {A C : Type}
    (endAct meansAct : A) (simple discursive : C) (partner : A → C)
    (cognitivePower : C → C) (appetitivePower : A → A) (proportion : C → A)
    (endPartner : partner endAct = simple) (meansPartner : partner meansAct = discursive)
    (distinct : simple ≠ discursive) (unity : cognitivePower simple = cognitivePower discursive)
    (correspondence : ∀ a, appetitivePower a = proportion (cognitivePower (partner a))) :
    endAct ≠ meansAct ∧ appetitivePower endAct = appetitivePower meansAct :=
  ⟨fun same => distinct (endPartner.symm.trans ((congrArg partner same).trans meansPartner)),
    Aquinas.Prima.willing_and_choosing_share_the_same_appetitive_power A C endAct meansAct simple discursive
      partner cognitivePower appetitivePower proportion endPartner meansPartner unity correspondence⟩

/-- III.18.4. Choice of a means is the proper act of free choice. The
    argument requires a concrete act of rational willing regarding means. -/
theorem rational_election_exhibits_free_choice {P A : Type}
    (christ : P) (willsMeans elects : P → A → Prop) (free : P → Prop)
    (means : ∃ a, willsMeans christ a) (choice : ∀ p a, willsMeans p a → elects p a)
    (power : ∀ p a, elects p a → free p) : free christ ∧ ∃ a, elects christ a := by
  obtain ⟨a, h⟩ := means
  have act := choice christ a h
  exact ⟨power christ a act, a, act⟩

/-- III.18.5. Under the formality of natural injury an event is refused;
    with respect to a further good it can be deliberately accepted. This
    possibility does not require changing the event itself. -/
theorem a_single_event_can_be_accepted_and_refused_under_different_respects :
    ∃ (wills : Bool → Unit → Prop), ¬ wills false () ∧ wills true () :=
  ⟨fun forEnd _ => forEnd = true,Bool.noConfusion,rfl⟩

/-- III.18.6. Full contrariety would require rejection of the very purpose
    of the higher will or effective opposition to its exercise. The proof
    keeps the lower motion and the ordering to the end both actual. -/
theorem natural_recoil_need_not_oppose_the_execution_of_a_higher_end {M G : Type}
    (motion : M) (endGood : G) (recoil : M → Prop) (willsEnd : G → Prop)
    (rejects obstructs conflict : M → G → Prop)
    (natural : recoil motion) (deliberate : willsEnd endGood)
    (opposition : ∀ m g, conflict m g → rejects m g ∨ obstructs m g)
    (acceptsEnd : ¬ rejects motion endGood) (unimpeded : ¬ obstructs motion endGood) :
    recoil motion ∧ willsEnd endGood ∧ ¬ conflict motion endGood :=
  ⟨natural,deliberate,fun h => (opposition motion endGood h).elim acceptsEnd unimpeded⟩

end Aquinas.BeingAndWill
