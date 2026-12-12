import Scholasticism.Aquinas.IntegralHumanity
import Scholasticism.Aquinas.AssumableNature

namespace Aquinas.OrderOfAssumption

/-- III.6.1. The body is apt as specifically human flesh. Applying the
    speciation lemma of III.5 identifies the rational soul on which that
    qualification depends. It assigns no earlier instant to the soul. -/
theorem aptitude_of_flesh_through_its_form {Body Soul : Type}
    (b : Body) (apt humanFlesh : Body → Prop) (forms : Soul → Body → Prop)
    (humanSoul rational : Soul → Prop) (suitable : apt b)
    (asHuman : ∀ x, apt x → humanFlesh x)
    (species : ∀ x, humanFlesh x → ∃ s, forms s x ∧ humanSoul s)
    (intellect : ∀ s, humanSoul s → rational s) :
    ∃ s, forms s b ∧ rational s :=
  Aquinas.IntegralHumanity.specifically_human_flesh_requires_a_rational_soul
    b humanFlesh forms humanSoul rational (asHuman b suitable) species intellect

/-- III.6.1 ad 3. A friend or introducer can be necessary for the coming
    about of a relation without being necessary for its continuance. -/
theorem mediation_at_inception_does_not_imply_continued_presence :
    ∃ (present begins persists : Bool → Prop),
      begins false ∧ present false ∧ (∀ t, begins t → present t) ∧
      persists true ∧ ¬ present true ∧ ¬ (∀ t, persists t → present t) :=
  ⟨fun t => t = false, fun t => t = false, fun _ => True, rfl, rfl,
    fun _ h => h, True.intro, Bool.noConfusion, fun h => Bool.noConfusion (h true True.intro)⟩

inductive Power where | intellect | sense
  deriving DecidableEq

/-- III.6.2. The powers have a common substantial bearer, while only
    intellect grounds the image in the operative respect under discussion. -/
theorem a_single_soul_has_distinguishable_powers :
    ∃ (bearer : Power → Unit) (reachesByKnowledge : Power → Prop),
      bearer .intellect = bearer .sense ∧ reachesByKnowledge .intellect ∧
        ¬ reachesByKnowledge .sense ∧ Power.intellect ≠ Power.sense :=
  ⟨fun _ => (), fun power => power = .intellect, rfl, rfl, Power.noConfusion, Power.noConfusion⟩

/-- III.6.2 ad 2. Lack of reparability can defeat the conjunction defining
    fitness independently of intellectual dignity. Use the earlier test. -/
theorem the_angelic_objection_does_not_deny_intellectual_dignity
    (reaches needsRepair : Aquinas.AssumableNature.CreatedKind → Prop)
    (humanImage : reaches .human) (humanWound : needsRepair .human)
    (irrational : ¬ reaches .irrational) (angel : ¬ needsRepair .angelic)
    (angelImage : reaches .angelic) : reaches .angelic ∧ ¬ (reaches .angelic ∧ needsRepair .angelic) := by
  have fits := Aquinas.AssumableNature.only_human_nature_meets_both_conditions
    reaches needsRepair humanImage humanWound irrational angel .angelic
  exact ⟨angelImage, fun h => Aquinas.AssumableNature.CreatedKind.noConfusion (fits.mp h)⟩

/-- III.6.3. Suppose the soul is created before incarnation. If already
    united, its independent temporal origin conflicts with the origin of
    a human soul as form. Otherwise its resulting independent subsistence
    would have to survive as a second subject or be destroyed. -/
theorem neither_branch_allows_preexistence
    (earlier united independent survives two lost : Prop)
    (formOrigin : earlier → united → False) (withoutWord : earlier → ¬ united → independent)
    (continuity : independent → survives ∨ lost) (second : survives → two)
    (unity : ¬ two) (preservation : ¬ lost) : ¬ earlier := by
  intro pre
  have without : ¬ united := formOrigin pre
  rcases continuity (withoutWord pre without) with remains | gone
  · exact unity (second remains)
  · exact preservation gone

/-- III.6.3 ad 3. Model belief in a promised Incarnation under an earlier
    purpose of grace. Justification of an earlier believer need not date
    the historical grace of Christ's soul to that believer's time. -/
theorem an_earlier_believer_can_receive_from_a_promised_incarnation :
    ∃ (purposed faithful justified incarnate : Bool → Prop),
      (∀ t, purposed t) ∧ (∀ t, purposed t → faithful t → justified t) ∧
      faithful false ∧ justified false ∧ ¬ incarnate false ∧ incarnate true :=
  ⟨fun _ => True, fun _ => True, fun _ => True, fun t => t = true,
    fun _ => True.intro, fun _ _ h => h, True.intro, True.intro, Bool.noConfusion, rfl⟩

/-- III.6.4. The first instant of each assumption coincides. Both temporal
    inequalities matter. The first follows from the constraint on assuming
    flesh as human; the converse follows from the soul's origin with the body. -/
theorem neither_part_precedes_the_other (bodyTime soulTime : Nat)
    (humanForm : ¬ bodyTime < soulTime) (embodiedOrigin : ¬ soulTime < bodyTime) :
    bodyTime = soulTime := Nat.le_antisymm (Nat.le_of_not_gt embodiedOrigin)
      (Nat.le_of_not_gt humanForm)

/-- III.6.4 ad 1–2. The presence of matter that can become flesh does not
    amount to the presence of the completed species. -/
theorem matter_in_potency_can_precede_completion :
    ∃ (matter informed humanFlesh : Bool → Prop), matter false ∧ ¬ humanFlesh false ∧
      (∀ t, humanFlesh t ↔ matter t ∧ informed t) ∧ humanFlesh true :=
  ⟨fun _ => True, fun t => t = true, fun t => t = true,
    True.intro, Bool.noConfusion, fun _ => ⟨fun h => ⟨True.intro,h⟩, And.right⟩, rfl⟩

inductive Object where | whole | part
  deriving DecidableEq

/-- III.6.5. Prior in intention, prior in the conceptual order of execution,
    and prior in time are different relations. One model realizes all three
    claims of the answer without a cycle in any strict ordering. -/
theorem the_whole_in_intention_and_parts_in_execution :
    ∃ (intention operation instant : Object → Nat),
      intention .whole < intention .part ∧ operation .part < operation .whole ∧
      instant .whole = instant .part ∧
      ¬ (∀ x y, intention x < intention y → instant x < instant y) := by
  let intends : Object → Nat | .whole => 0 | .part => 1
  let executes : Object → Nat | .whole => 1 | .part => 0
  refine ⟨intends, executes, fun _ => 0, by decide, by decide, rfl, ?_⟩
  intro transfer
  exact Nat.lt_irrefl 0 (transfer .whole .part (by decide))

/-- III.6.6. Grace of union is the very term. Habitual grace follows it.
    Neither can occupy an explanatory place strictly prior to that term. -/
theorem grace_as_term_and_as_consequence_cannot_mediate {Gift : Type}
    (term unionGrace habit : Gift) (before : Gift → Gift → Prop)
    (irrefl : ∀ x, ¬ before x x) (trans : ∀ x y z, before x y → before y z → before x z)
    (identity : unionGrace = term) (consequence : before term habit) :
    ¬ before unionGrace term ∧ ¬ before habit term := by
  subst unionGrace
  exact ⟨irrefl term, fun supposed => irrefl term (trans term habit term consequence supposed)⟩

/-- III.6.6 ad 3. Moving/efficient mediation supplies no inference to
    a formal medium. In Aquinas's analogy breath forms the outward voice. -/
theorem forming_the_instrument_does_not_make_one_a_formal_medium :
    ∃ (moves informs : Bool → Bool → Prop), moves false true ∧ ¬ informs false true ∧
      ¬ (∀ x y, moves x y → informs x y) :=
  ⟨fun x y => x = false ∧ y = true, fun _ _ => False, ⟨rfl,rfl⟩, id,
    fun h => h false true ⟨rfl,rfl⟩⟩

/-- III.6.1 ad 1–2 and III.6.4 ad 3. Order of dependence for bare being,
    order of dignity, and dependence of aptitude are measured differently.
    The flesh can be immediately caused as a being, yet require animation
    to belong to a rational nature apt for a personal union. -/
theorem immediate_causation_and_mediated_aptitude (being alive apt : Prop)
    (created : being) (aptitude : apt → alive) :
    being ∧ (¬ alive → ¬ apt) := ⟨created, fun dead h => dead (aptitude h)⟩

/-- III.6.1, co., ad 2. Individuating a composite and resembling a subject
    already subsisting need not give the same ranking to matter and form. -/
theorem rank_in_dignity_and_material_individuation :
    ∃ (dignity individuates : Bool → Nat),
      dignity false < dignity true ∧ individuates true < individuates false :=
  ⟨fun soul => if soul then 1 else 0, fun soul => if soul then 0 else 1,
    by decide, by decide⟩

/-- III.6.2 ad 3. The essence is presupposed by its powers; among powers
    the intellectual is superior to the sensory. Reversing these predicates
    in the objection would amount to changing the kind of priority. -/
theorem essence_presupposed_in_every_exercise {S : Type} (subject : S)
    (hasSoul : S → Prop) (exercises : S → Power → Prop)
    (root : ∀ s p, exercises s p → hasSoul s) (thinks : exercises subject .intellect) :
    hasSoul subject ∧ ∀ s, ¬ hasSoul s → ¬ exercises s .sense :=
  ⟨root subject .intellect thinks, fun s none active => none (root s .sense active)⟩

/-- III.6.3 ad 1–2. A dignity superior to that of angels is compatible
    with a later temporal origin for the human soul. -/
theorem dignity_does_not_fix_an_earlier_date :
    ∃ (excellence birth : Bool → Nat),
      excellence false < excellence true ∧ birth false < birth true ∧
      ¬ (∀ a b, excellence a < excellence b → birth b ≤ birth a) := by
  let index := fun human : Bool => if human then 1 else 0
  exact ⟨index,index,by decide,by decide,fun all => (by decide : ¬ 1 ≤ 0)
    (all false true (by decide))⟩

/-- III.6.5 ad 2 and 3. Simplicity and completeness give different
    comparisons of a part with the whole. A union that constitutes a
    natural whole can be the starting point of a further personal relation. -/
theorem likeness_in_perfection_and_likeness_in_simplicity :
    ∃ (complete simple : Object → Nat), complete .part < complete .whole ∧
      simple .whole < simple .part :=
  ⟨(fun | .whole => 1 | .part => 0), (fun | .whole => 0 | .part => 1), by decide, by decide⟩

/-- III.6.6 ad 1–2. A habit perfects cognition and love. Its causal role
    in such activity is distinct from the subsistence of the one who acts.
    The example realizes the contrast between substantial form and habit. -/
theorem habitual_operation_differs_from_personal_subsistence :
    ∃ (subsists hasHabit operates : Bool → Prop), (∀ s, subsists s) ∧
      (∀ s, operates s → hasHabit s) ∧ operates true ∧ ¬ hasHabit false ∧
      ¬ (∀ s, subsists s → hasHabit s) :=
  ⟨fun _ => True, fun s => s = true, fun s => s = true, fun _ => True.intro,
    fun _ h => h, rfl, Bool.noConfusion, fun all => Bool.noConfusion (all false True.intro)⟩

end Aquinas.OrderOfAssumption
