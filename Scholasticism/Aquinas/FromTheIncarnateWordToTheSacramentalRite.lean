import Scholasticism.Aquinas.TertiaSacramentalMinistry

namespace Aquinas.FromTheIncarnateWordToTheSacramentalRite

/-- III.60 prologue and III.62.5. The prologue explicitly attributes sacramental efficacy to the incarnate Word. Aquinas clarifies the relation through an instrument joined to the principal agent and a further instrument which it moves. Reception of power is compatible with the sign having no independent power to confer grace. -/
theorem the_power_of_a_sacramental_sign_is_received_through_the_humanity_of_the_incarnate_word {Term : Type}
    (divinity humanity rite : Term)
    (moves : Term → Term → Prop)
    (receivesEfficacy : Term → Term → Prop)
    (independent : Term → Prop)
    (union : moves divinity humanity)
    (institution : moves humanity rite)
    (instrumentalPower : ∀ x y z, moves x y → moves y z → receivesEfficacy z x)
    (separateInstrument : ¬ independent rite) :
    receivesEfficacy rite divinity ∧ ¬ (∀ s, receivesEfficacy s divinity → independent s) := by
  obtain ⟨joined,first,second⟩ := Aquinas.Tertia.a_joined_instrument_mediates_action_on_a_separate_instrument Term divinity humanity rite moves union institution
  have received := instrumentalPower _ _ _ first second
  exact ⟨received,fun rule => separateInstrument (rule _ received)⟩

/-- III.62 prologue and III.63.6. Divine grace is the principal effect. Character is a further effect in the sacraments designating a person for divine worship. Aquinas gives penance as an instance which restores the prior state of the recipient. It prevents the two classes of effects from being coextensive. -/
theorem a_sacrament_can_have_grace_as_its_principal_effect_without_imprinting_a_character {Rite : Type}
    (baptism confirmation orders penance : Rite)
    (deputes marks givesGrace : Rite → Prop)
    (entrance : deputes baptism)
    (strength : deputes confirmation)
    (ministry : deputes orders)
    (characterRule : ∀ r, deputes r → marks r)
    (restoration : givesGrace penance)
    (noNewOffice : ¬ marks penance) :
    (marks baptism ∧ marks confirmation ∧ marks orders) ∧ ¬ (∀ r, givesGrace r → marks r) := by
  have three := Aquinas.Tertia.the_three_sacramental_designations_are_distinguished_by_their_offices Rite baptism confirmation orders deputes marks entrance strength ministry characterRule
  exact ⟨three,fun rule => noNewOffice (rule _ restoration)⟩

/-- III.64 prologue and III.64.1. The prologue asks about authority and ministry. A personal minister and an administered sign can both be instruments under one principal cause while remaining distinct. One principal therefore need not have a single instrument. -/
theorem different_ministerial_instruments_can_depend_on_one_principal_authority {Instrument Principal : Type}
    (minister rite : Instrument)
    (god : Principal)
    (actsThrough : Principal → Instrument → Prop)
    (instrumentOf : Instrument → Principal → Prop)
    (person : actsThrough god minister)
    (sign : actsThrough god rite)
    (agency : ∀ x y, actsThrough x y → instrumentOf y x)
    (distinct : minister ≠ rite) :
    (instrumentOf minister god ∧ instrumentOf rite god) ∧ ¬ (∀ i j, instrumentOf i god → instrumentOf j god → i = j) := by
  have pair := Aquinas.Tertia.different_external_ministers_can_belong_to_one_principal_interior_agency Instrument Principal minister rite god actsThrough instrumentOf person sign agency
  exact ⟨pair,fun onlyOne => distinct (onlyOne _ _ pair.1 pair.2)⟩

end Aquinas.FromTheIncarnateWordToTheSacramentalRite
