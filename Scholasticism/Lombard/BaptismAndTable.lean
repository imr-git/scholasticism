import Scholasticism.Lombard.VirtuesAndLaw
namespace Lombard

/-- IV.1.5–10, pl-l4d1c8-d1e124. Gregorian evidence about earlier recipients defeats unrestricted retrojection of the later rite. -/
theorem a_remedy_before_circumcision_exceeds_the_later_rite {Recipient : Type}
    (early : Recipient)
    (hasRemedy circumcised riteInstituted : Recipient → Prop)
    (faith : hasRemedy early)
    (priorAge : ¬ riteInstituted early)
    (rite : ∀ p, circumcised p → riteInstituted p) :
    ∃ p, hasRemedy p ∧ ¬ circumcised p := by
  exact ⟨early, faith, fun h => priorAge (rite early h)⟩

/-- IV.2.1–6, pl-l4d2c3-d1e112 and pl-l4d2c5-d1e115. Antecedent signification is distinguished from the power of the Christian rite. -/
theorem johns_baptism_signifies_beyond_what_it_confers {Rite : Type}
    (johns : Rite)
    (preparesForRemission confersRemission : Rite → Prop)
    (preparation : preparesForRemission johns)
    (limit : ¬ confersRemission johns) :
    ¬ (∀ r, preparesForRemission r → confersRemission r) := by
  exact fun transfer => limit (transfer johns preparation)

/-- IV.3.1–9, pl-l4d3c7-d1e152. The objector confuses the validity of the baptism with observance of customary triple immersion. -/
theorem valid_single_immersion_and_local_custom {Rite : Type}
    (single : Rite)
    (baptism followsCustom triple : Rite → Prop)
    (valid : baptism single)
    (once : ¬ triple single)
    (localRule : ∀ r, followsCustom r → triple r) :
    ∃ r, baptism r ∧ ¬ followsCustom r := by
  exact ⟨single, valid, fun h => once (localRule single h)⟩

/-- IV.4.1–7, pl-l4d4c1-d1e115. Two unlike cases break the converse implications. -/
theorem baptismal_sign_and_fruit_have_different_extensions {Recipient : Type}
    (insincere martyr : Recipient)
    (waterRite savingFruit opposed : Recipient → Prop)
    (sign : waterRite insincere)
    (obstruction : opposed insincere)
    (barrier : ∀ p, opposed p → ¬ savingFruit p)
    (passion : savingFruit martyr)
    (noWater : ¬ waterRite martyr) :
    ¬ (∀ p, waterRite p → savingFruit p) ∧ ¬ (∀ p, savingFruit p → waterRite p) := by
  exact ⟨fun all => barrier insincere obstruction (all insincere sign), fun all => noWater (all martyr passion)⟩

/-- IV.5.1–3. The goodness of the baptism is indexed to Christ’s retained power. -/
theorem distinct_ministers_can_administer_one_principals_baptism {Rite Agent Effect : Type}
    (goodRite badRite : Rite)
    (christ : Agent)
    (principal minister : Rite → Agent)
    (power : Agent → Effect)
    (first : principal goodRite = christ)
    (second : principal badRite = christ)
    (different : minister goodRite ≠ minister badRite) :
    minister goodRite ≠ minister badRite ∧ power (principal goodRite) = power (principal badRite) := by
  exact ⟨different, congrArg power (first.trans second.symm)⟩

/-- IV.6.1–7, pl-l4d6c5-d1e115. The question about play distinguishes the act’s intention from outward signs. -/
theorem a_simulated_washing_can_satisfy_outward_features {Act : Type}
    (play : Act)
    (immerses formula intendsBaptism baptism : Act → Prop)
    (water : immerses play)
    (words : formula play)
    (onlyPlay : ¬ intendsBaptism play)
    (intention : ∀ a, baptism a → intendsBaptism a) :
    ¬ (∀ a, immerses a → formula a → baptism a) := by
  exact fun exterior => onlyPlay (intention play (exterior play water words))

/-- IV.7.1–5, pl-l4d7c3-d1e118. A baptized subject awaiting confirmation distinguishes the gifts as here described. -/
theorem confirmation_strengthening_is_not_another_regeneration {Stage : Type}
    (afterBaptism : Stage)
    (regenerated strengthenedByConfirmation : Stage → Prop)
    (baptism : regenerated afterBaptism)
    (awaits : ¬ strengthenedByConfirmation afterBaptism) :
    ¬ (∀ s, regenerated s ↔ strengthenedByConfirmation s) := by
  exact fun identical => awaits ((identical afterBaptism).mp baptism)

/-- IV.8.1–7, pl-l4d8c7-d1e112. Distinguish the two referents of the altar sign. -/
theorem eucharistic_signification_exceeds_sacramental_containment {Reality : Type}
    (body unity : Reality)
    (signified contained : Reality → Prop)
    (realBody : contained body)
    (signOfBody : signified body)
    (church : signified unity)
    (otherMode : ¬ contained unity) :
    (signified body ∧ contained body) ∧ ¬ (∀ x, signified x → contained x) := by
  exact ⟨⟨signOfBody, realBody⟩, fun all => otherMode (all unity church)⟩

/-- IV.9.1–3, pl-l4d9c2-d1e155. The spiritual condition is absent in someone who nonetheless receives sacramentally. -/
theorem unworthy_communicant_distinguishes_two_modes_of_eating {Recipient : Type}
    (unworthy : Recipient)
    (receivesSacrament eatsSpiritually unitedInCharity : Recipient → Prop)
    (receives : receivesSacrament unworthy)
    (unworthyState : ¬ unitedInCharity unworthy)
    (fruit : ∀ p, eatsSpiritually p → unitedInCharity p) :
    ∃ p, receivesSacrament p ∧ ¬ eatsSpiritually p := by
  exact ⟨unworthy, receives, fun h => unworthyState (fruit unworthy h)⟩

/-- IV.10.1–2, pl-l4d10c2-d1e183. The distinction of the signs does not duplicate their personal referent. -/
theorem two_species_refer_to_the_same_present_christ {Species Person : Type}
    (bread wine : Species)
    (christ : Person)
    (present : Species → Person)
    (species : bread ≠ wine)
    (first : present bread = christ)
    (second : present wine = christ) :
    bread ≠ wine ∧ present bread = present wine := by
  exact ⟨species, first.trans second.symm⟩

end Lombard
