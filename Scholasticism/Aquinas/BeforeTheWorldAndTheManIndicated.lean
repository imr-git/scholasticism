import Scholasticism.Aquinas.ConcretePredication

namespace Aquinas.BeforeTheWorldAndTheManIndicated

open Aquinas.ConcretePredication

/-- III.16.9 arg. 1, s.c., co., ad 1. In Augustine's reading of John 17,
the humanity can be predestined before the world without then existing.
The subject who is later human is the one already existing Son. -/
theorem prior_appointment_of_the_human_mediator_is_compatible_with_one_unchanging_personal_referent
    {Being : Type} (pointed son : Being) (existsAt human appointed : Being → Bool → Prop)
    (identifies : pointed = son) (eternal : ∀ t, existsAt son t) (before : ¬ human son false)
    (assumed : human son true) (appointedBefore : appointed son false) :
    (appointed son false ∧ ¬ human son false) ∧
    Begins (human pointed) ∧ ¬ Begins (existsAt pointed) :=
  ⟨⟨appointedBefore, before⟩, this_man_names_the_person_who_already_existed
    pointed son existsAt human identifies eternal before assumed⟩

/-- III.16.9 arg. 2 and ad 2. The inclusion suffices for the positive
later half of beginning. The missing premise is the earlier negation of
the wider predicate, as the example of changing color shows. -/
theorem the_later_affirmation_transfers_to_the_genus_while_its_earlier_negation_can_fail :
    ∃ narrow broad : Bool → Prop, (∀ t, narrow t → broad t) ∧
      Begins narrow ∧ broad true ∧ broad false := by
  obtain ⟨narrow, broad, subset, start, noStart⟩ := beginning_a_specific_predicate_does_not_begin_its_genus
  have after := subset true start.2
  have before : broad false := Classical.byContradiction fun absent => noStart ⟨absent, after⟩
  exact ⟨narrow, broad, subset, start, after, before⟩

/-- III.16.9 arg. 3, co., ad 3. Acquiring the office of bearer of
humanity need not bring the bearer into existence. The countermodel
to the unqualified formula remains relevant under Aquinas's further
rule for avoiding an Arian reading. -/
theorem acquiring_the_relation_of_bearing_humanity_does_not_begin_the_existence_of_the_bearer
    (existsAt bearsHumanity : Bool → Prop) (always : ∀ t, existsAt t)
    (newRelation : Begins bearsHumanity) (utteranceAllowed : Prop)
    (avoid : ¬ Begins existsAt → ¬ utteranceAllowed) :
    (bearsHumanity true ∧ existsAt false) ∧ ¬ Begins existsAt ∧ ¬ utteranceAllowed := by
  have noBeginning := fun h : Begins existsAt => h.1 (always false)
  exact ⟨⟨newRelation.2, always false⟩, noBeginning, avoid noBeginning⟩

end Aquinas.BeforeTheWorldAndTheManIndicated
