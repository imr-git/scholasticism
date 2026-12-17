import Scholasticism.Aquinas.AngelicEnd
import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.AssumableNature

inductive CreatedKind where | irrational | angelic | human
  deriving DecidableEq

/-- III.4.1. Fittingness is tested on the side of the creature, under both
    its capacity for knowing and loving and the need for repair in its kind. -/
theorem only_human_nature_meets_both_conditions (reaches needsRepair : CreatedKind → Prop)
    (image : reaches .human) (wound : needsRepair .human)
    (traceOnly : ¬ reaches .irrational) (noRemedialNeed : ¬ needsRepair .angelic) :
    ∀ k, reaches k ∧ needsRepair k ↔ k = .human := by
  intro k
  cases k with
  | human => exact ⟨fun _ => rfl, fun _ => ⟨image, wound⟩⟩
  | irrational => exact ⟨fun h => (traceOnly h.1).elim, fun h => CreatedKind.noConfusion h⟩
  | angelic => exact ⟨fun h => (noRemedialNeed h.2).elim, fun h => CreatedKind.noConfusion h⟩

/-- III.4.1 ad 3 calls back to I.64.2. An obstinate end remains an obstacle
    to a later healing that would remove that very end. -/
theorem the_angelic_objection_depends_on_the_fixed_end
    (E T : Type) (a : E) (first later : T) (bad healed : E → T → Prop) (subsequent : T → T → Prop)
    (choice : bad a first) (time : subsequent first later)
    (fixed : ∀ x t u, bad x t → subsequent t u → bad x u)
    (remedy : ∀ x t, healed x t → ¬ bad x t) : ¬ healed a later := by
  have persistent := Aquinas.Prima.a_fixed_angelic_choice_and_later_obstinacy
    E T a first later bad subsequent choice time fixed
  exact fun h => remedy a later h persistent.2

/-- III.4.2. A pre-existing distinct rational subject could either survive
    or perish. Survival in a single person is excluded by III.2.3. The
    supposition of an assumption that destroys its subject is excluded
    separately by the end of preserving the assumed subject. -/
theorem a_distinct_preexistent_person_is_not_assumed {Hyp Person : Type}
    (word other : Hyp) (asPerson : Hyp → Person) (bearer : Person → Hyp)
    (rational : Hyp → Prop) (recover : ∀ h, rational h → bearer (asPerson h) = h)
    (rWord : rational word) (rOther : rational other) (distinct : word ≠ other)
    (assumed survives : Prop) (preserves : assumed → survives)
    (one : survives → asPerson word = asPerson other) : ¬ assumed := by
  intro h
  exact distinct (Aquinas.PersonalUnion.one_person_excludes_two_rational_hypostases asPerson bearer
    rational recover rWord rOther (one (preserves h)))

/-- III.4.2 ad 3. Preventing a distinct personality from ever arising is
    consistent with its genesis under the contrary supposition. -/
theorem preventing_subsistence_is_not_destroying_a_person :
    ∃ own : Bool → Bool → Prop,
      (∀ t, ¬ own true t) ∧ own false true ∧ ¬ (own true false ∧ ¬ own true true) :=
  ⟨fun union t => union = false ∧ t = true, fun _ h => Bool.noConfusion h.1,
    ⟨rfl, rfl⟩, fun h => Bool.noConfusion h.1.1⟩

/-- III.4.3. The concrete personal referent of "man" is the terminus.
    It does not follow that this very referent was the presupposed object
    of assumption; taking the humanity is sufficient to be called man. -/
theorem concrete_predication_and_the_object_of_assumption {Nature Person : Type}
    (human : Nature) (word : Person) (has assumes : Person → Nature → Prop)
    (man preobject : Person → Prop) (incarnate : assumes word human)
    (vests : ∀ p n, assumes p n → has p n) (predicate : ∀ p, has p human → man p)
    (hasTerm : Person → Prop) (terminus : hasTerm word)
    (priority : ∀ p, preobject p → ¬ hasTerm p) : man word ∧ ¬ preobject word :=
  ⟨predicate word (vests word human incarnate), fun prior => priority word prior terminus⟩

/-- III.4.4. Even granting a separately existing universal for argument's
    sake, its generality conflicts with individuation, a particular meritorious
    act, and the sensible appearance each required by the proposed union. -/
theorem a_separate_universal_fails_each_test (separate individual merits visible : Prop)
    (general : separate → ¬ individual) (noOwnAct : separate → ¬ merits)
    (intelligibleOnly : separate → ¬ visible) :
    (individual → ¬ separate) ∧ (merits → ¬ separate) ∧ (visible → ¬ separate) :=
  ⟨fun i s => general s i, fun m s => noOwnAct s m, fun v s => intelligibleOnly s v⟩

/-- III.4.4 ad 1. One individual can stand as a cause in relation to all
    without being what is predicated in common of them. -/
theorem a_universal_cause_can_be_an_individual :
    ∃ (cause : Bool → Bool → Prop) (universalType : Bool → Prop),
      (∀ p, cause true p) ∧ ¬ universalType true :=
  ⟨fun c _ => c = true, fun c => c = false, fun _ => rfl, Bool.noConfusion⟩

/-- III.4.5. With two genuinely distinct human supposits, the claim that
    every instance terminates only in the Word collapses their plurality. -/
theorem distinct_human_subjects_exclude_universal_personal_assumption {Hyp : Type}
    (word : Hyp) (human assumed : Hyp → Prop) (plural : ∃ a b, human a ∧ human b ∧ a ≠ b)
    (one : ∀ h, assumed h → h = word) : ¬ ∀ h, human h → assumed h := by
  intro every
  obtain ⟨a, b, ha, hb, distinct⟩ := plural
  exact distinct ((one a (every a ha)).trans (one b (every b hb)).symm)

/-- III.4.6. A representative can come from the lineage that was overcome,
    bring victory to that lineage, and remain personally free of its fault.
    Aquinas's claim is comparative, granting another possible origin. -/
theorem the_victor_can_come_from_the_defeated_lineage {Person Lineage : Type}
    (adam christ : Person) (line : Person → Lineage) (fault wins : Person → Prop)
    (defeated restored : Lineage → Prop) (loss : defeated (line adam))
    (same : line christ = line adam) (victory : wins christ)
    (represents : ∀ p, wins p → restored (line p)) (original : fault adam) (innocent : ¬ fault christ) :
    defeated (line christ) ∧ restored (line adam) ∧ christ ≠ adam := by
  refine ⟨same.symm ▸ loss, same ▸ represents christ victory, ?_⟩
  exact fun eq => innocent (eq ▸ original)

/-- III.4.4. The intelligible exemplar already present in the Word cannot
    begin to be present through a temporal assumption. In a human thinker,
    representing an assumption is compatible with a false representation. -/
theorem two_ways_to_be_present_to_an_intellect (present : Bool → Prop)
    (eternal : ∀ t, present t) :
    ¬ (¬ present false ∧ present true) ∧
      ∃ (represents occurs : Bool → Prop), represents true ∧ ¬ occurs true :=
  ⟨fun first => first.1 (eternal false),
    ⟨fun _ => True, fun _ => False, True.intro, id⟩⟩

/-- III.4.6. Adam's line can supply a representative answering to its own
    injury, although another origin could supply an individual for assumption.
    Only the first satisfies the special condition of a same-line reparation. -/
theorem a_fitting_lineage_does_not_exhaust_possible_origins :
    ∃ (possible satisfiesFor : Bool → Prop),
      possible false ∧ possible true ∧ satisfiesFor true ∧ ¬ satisfiesFor false :=
  ⟨fun _ => True, fun fromAdam => fromAdam = true, True.intro, True.intro, rfl, Bool.noConfusion⟩

end Aquinas.AssumableNature
