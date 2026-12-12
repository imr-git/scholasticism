import Aesop

namespace Suarez.Causes

/-- DM XXIV.1, §§2–6, 9–12. Within one intention, what an agent seeks only for a further good
    must eventually lead to something sought for its own sake. That good can be ultimate within
    the agent’s project and still be ordered to God in the wider order. A mere succession of
    projects over time does not constitute one endless sequence within a single intention. -/
theorem dm_24_01_ultimate_ends {α : Type u}
    (purposeful : α → Prop)
    (soughtWithin finalWithinIntention orderedToHighestGood : α → α → Prop)
    (soughtForFurtherGoodWithin : α → α → α → Prop)
    (intention god : α)
    (intention_rule : purposeful intention)
    (termination : purposeful intention → (∃ g, soughtWithin g intention ∧ ¬ (∃ h, soughtForFurtherGoodWithin g h intention)))
    (relative : ∀ g, soughtWithin g intention ∧ ¬ (∃ h, soughtForFurtherGoodWithin g h intention) → finalWithinIntention g intention)
    (universal : ∀ g, finalWithinIntention g intention → orderedToHighestGood g god) :
    ∃ g, finalWithinIntention g intention ∧ orderedToHighestGood g god := by
  obtain ⟨g, hg⟩ := termination intention_rule
  have h := relative g hg
  exact ⟨g, h, universal g h⟩

/-- DM XXIV.1, §§9–13. The first agent directs its works to a good it seeks for its own sake. On
    Suárez’s premise that God needs no good outside God, nothing external can supply the ultimate
    motive. Divine goodness is therefore the ultimate end of the order God creates. -/
theorem dm_24_01_universal_final_good {α : Type u}
    (ultimateMotiveOf needsAnOutsideGood : α → α → Prop)
    (ultimateEndOfCreatedOrder : α → Prop)
    (god divineGood : α)
    (intention : ∃ e, ultimateMotiveOf e god)
    (sufficiency : ∀ e, ultimateMotiveOf e god → e = divineGood ∨ needsAnOutsideGood god e)
    (perfection : ∀ e, ¬ needsAnOutsideGood god e)
    (order_of_creation : ∀ e, ultimateMotiveOf e god → ultimateEndOfCreatedOrder e) :
    ultimateEndOfCreatedOrder divineGood := by
  obtain ⟨e, he⟩ := intention
  have eqGood : e = divineGood := (sufficiency e he).resolve_right (perfection e)
  exact eqGood ▸ order_of_creation e he

/-- Finite succession of goods within one intention. Each step pursues
    the present good for the sake of the next good. -/
inductive EndChain {Good : Type u} (forSakeOf : Good → Good → Prop) : Good → Good → Prop where
  | stop (g : Good) : EndChain forSakeOf g g
  | step {g h last : Good} : forSakeOf g h → EndChain forSakeOf h last → EndChain forSakeOf g last

/-- DM XXIV.1 §§2–6. Take a step whenever a person seeks one good for the sake of another within
    a single intention. Assuming that these steps cannot continue indefinitely, the proof derives
    a finite route from each starting good to one that is last in that intention. The termination
    assumption is explicit. -/
theorem dm_24_01_termination_of_intention {Good : Type u}
    (forSakeOf : Good → Good → Prop)
    (noRegress : WellFounded (fun further present => forSakeOf present further))
    (initial : Good) :
    ∃ last, EndChain forSakeOf initial last ∧ ¬ ∃ further, forSakeOf last further := by
  induction initial using noRegress.induction with
  | h present ih =>
    by_cases more : ∃ next, forSakeOf present next
    · obtain ⟨next, step⟩ := more
      obtain ⟨last, chain, terminal⟩ := ih next step
      exact ⟨last, .step step chain, terminal⟩
    · exact ⟨present, .stop present, more⟩

/-- DM XXIV.2, §§8–10, 13–15. A creature can act for a particular good without having God in
    mind. As first agent, God still orders the creature’s positive activity to divine goodness. A
    wrongful choice requires a further distinction between the action that takes place and what
    makes it wrong. -/
theorem dm_24_02_ultimate_end_and_created_intention {α : Type u}
    (seeksForSakeOf ultimatelyOrderedTo explicitlyConceives explicitlyIntends : α → α → Prop)
    (a prox god : α)
    (proximate : seeksForSakeOf a prox)
    (direction : seeksForSakeOf a prox → ultimatelyOrderedTo a god)
    (unaware : ¬ explicitlyConceives a god)
    (intention : explicitlyIntends a god → explicitlyConceives a god) :
    ultimatelyOrderedTo a god ∧ ¬ explicitlyIntends a god := by
  aesop

/-- DM XXIV.2, §§8, 11–15. Even a wrongful act has a positive reality. Insofar as it comes from
    God, that reality is directly ordered to divine goodness. The disorder that makes the act
    sinful has no such source or end. The agent can seek a particular apparent good without
    explicitly intending God, while whatever is good in that object gives the act an implicit
    orientation to the highest good. -/
theorem dm_24_02_positive_act_and_moral_defect {α : Type u}
    (actionInsofarAsReal proceedsFromGod godOrdersToOwnGoodness directlyOrderedToGodsGoodness participatesInGoodness implicitlyDirectedToGodByChoice creatureConsidersGodAsEnd creatureExplicitlyIntendsGod : α → Prop)
    (moralDefectOf creatureSeeksUnderAspectOfGood : α → α → Prop)
    (act defect proximate : α)
    (positive : actionInsofarAsReal act)
    (first_agent : actionInsofarAsReal act → proceedsFromGod act)
    (divine_intention : ∀ x, proceedsFromGod x → godOrdersToOwnGoodness x)
    (direct_finality : ∀ x, godOrdersToOwnGoodness x → directlyOrderedToGodsGoodness x)
    (moral_defect : moralDefectOf defect act)
    (privative : moralDefectOf defect act → ¬ proceedsFromGod defect)
    (restriction : directlyOrderedToGodsGoodness defect → proceedsFromGod defect)
    (particular : creatureSeeksUnderAspectOfGood act proximate ∧ participatesInGoodness proximate)
    (participation : creatureSeeksUnderAspectOfGood act proximate ∧ participatesInGoodness proximate → implicitlyDirectedToGodByChoice act)
    (unconsidered : ¬ creatureConsidersGodAsEnd act)
    (explicit : creatureExplicitlyIntendsGod act → creatureConsidersGodAsEnd act) :
    (proceedsFromGod act ∧ directlyOrderedToGodsGoodness act) ∧ (¬ proceedsFromGod defect ∧ ¬ directlyOrderedToGodsGoodness defect) ∧ implicitlyDirectedToGodByChoice act ∧ ¬ creatureExplicitlyIntendsGod act := by
  aesop

end Suarez.Causes
