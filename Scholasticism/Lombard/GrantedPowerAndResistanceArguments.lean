import Scholasticism.Lombard.CountingFaultsAndFinalImpenitenceArguments
namespace Lombard

/-- II.44.1 §§1–2. SCTA pl-l2d44c1-d1e108, pl-l2d44c1-d1e111. The a fortiori argument concerning recovery of the good will. -/
theorem the_fallen_angels_inability_rules_out_self_restoration_on_the_comparison {Nature : Type}
    (human angel : Nature)
    (selfRestores providedGood recovers : Nature → Prop)
    (comparison : selfRestores human → selfRestores angel)
    (fallenAngel : ¬ selfRestores angel)
    (sources : ∀ n, recovers n → selfRestores n ∨ providedGood n) :
    ¬ selfRestores human ∧ (recovers human → providedGood human) := by
  have unable : ¬ selfRestores human := fun h => fallenAngel (comparison h)
  exact ⟨unable, fun h => (sources human h).resolve_left unable⟩

/-- II.44.1 §3. SCTA pl-l2d44c1-d1e116, pl-l2d44c1-d1e120, pl-l2d44c1-d1e126, pl-l2d44c1-d1e131, pl-l2d44c1-d1e134. Granted power does not establish that the harmful intention is given. -/
theorem a_granted_capacity_to_harm_can_be_exercised_from_the_agents_own_malice {Person : Type}
    (wrongdoer : Person)
    (hasPower grant intendsHarm ownMalice givenMalice : Person → Prop)
    (power : hasPower wrongdoer)
    (universal : ∀ p, hasPower p → grant p)
    (will : intendsHarm wrongdoer)
    (source : ∀ p, intendsHarm p → ownMalice p)
    (distinction : ∀ p, ownMalice p → ¬ givenMalice p) :
    (grant wrongdoer ∧ ownMalice wrongdoer) ∧ ¬ (∀ p, grant p → givenMalice p) := by
  have permission := universal wrongdoer power
  have malice := source wrongdoer will
  exact ⟨⟨permission, malice⟩, fun inference => distinction wrongdoer malice (inference wrongdoer permission)⟩

/-- II.44.2 §§1–2. SCTA pl-l2d44c2-d1e108, pl-l2d44c2-d1e111, pl-l2d44c2-d1e114, pl-l2d44c2-d1e120. The tax case and the conflicting command distinguish office from the obligation attaching to a given demand. -/
theorem a_prince_may_be_obeyed_in_tribute_and_resisted_in_a_conflicting_command {Command : Type}
    (tax evil : Command)
    (ordered authorized divineBan owed resisted : Command → Prop)
    (prince : ordered tax ∧ ordered evil)
    (tribute : authorized tax ∧ ¬ divineBan tax)
    (offense : divineBan evil)
    (lawful : ∀ x, ordered x → authorized x → ¬ divineBan x → owed x)
    (higher : ∀ x, ordered x → divineBan x → resisted x)
    (conflict : ∀ x, resisted x → ¬ owed x) :
    owed tax ∧ resisted evil ∧ ¬ (∀ x, ordered x → owed x) := by
  have obey := lawful tax prince.1 tribute.1 tribute.2
  have resist := higher evil prince.2 offense
  exact ⟨obey, resist, fun all => conflict evil resist (all evil prince.2)⟩

end Lombard
