import Scholasticism.Aquinas.TertiaPassion

namespace Aquinas.Tertia

/-- ST III.48.1. Merit through union of head and members. -/
theorem the_heads_work_can_merit_for_those_united_to_the_head
    (E : Type)
    (christ member : E)
    (headOf : E → E → Prop)
    (hasGracedMerit : E → Prop)
    (meritsFor : E → E → Prop)
    (union : headOf christ member)
    (charity : hasGracedMerit christ)
    (extensionRule : ∀ x y, headOf x y → hasGracedMerit x → meritsFor x y)
    : meritsFor christ member := extensionRule christ member union charity

/-- ST III.48.2. Superabundant satisfaction. -/
theorem an_offering_in_excess_of_the_debt_is_at_least_sufficient_for_satisfaction
    (gift offense : Nat)
    (superabundance : offense < gift)
    : offense ≤ gift ∧ gift ≠ offense := ⟨Nat.le_of_lt superabundance, (Nat.ne_of_lt superabundance).symm⟩

/-- ST III.48.3. The offering, offerer and recipient. -/
theorem the_one_offerer_can_also_be_the_offering
    (E : Type)
    (christ father : E)
    (offersTo : E → E → E → Prop)
    (selfOffering : offersTo christ christ father)
    : ∃ giver gift, giver = gift ∧ offersTo giver gift father := ⟨christ, christ, rfl, selfOffering⟩

/-- ST III.48.4. Redemption as release through a price. -/
theorem a_price_that_discharges_the_obligation_grounds_the_name_redemption
    (E : Type)
    (person : E)
    (pricePaid debtDischarged redeemed : E → Prop)
    (price : pricePaid person)
    (satisfaction : ∀ x, pricePaid x → debtDischarged x)
    (redemption : ∀ x, debtDischarged x → redeemed x)
    : redeemed person := redemption person (satisfaction person price)

/-- ST III.48.5. The immediate role of the redeemer. -/
theorem the_immediate_giver_of_the_price_is_distinct_from_the_principal_source
    (E : Type)
    (christ father price : E)
    (givesAsPrice empowers : E → E → Prop)
    (humanity : givesAsPrice christ price)
    (firstCause : empowers father christ)
    : ∃ giver, empowers father giver ∧ givesAsPrice giver price := ⟨christ, firstCause, humanity⟩

/-- ST III.48.6. Efficient causation through the humanity. -/
theorem an_instrumental_saving_effect_depends_on_the_principal_agent
    (E : Type)
    (divinity humanity salvation : E)
    (moves produces : E → E → Prop)
    (instrument : moves divinity humanity)
    (work : produces humanity salvation)
    (principal : ∀ x y e, moves x y → produces y e → produces x e)
    : produces divinity salvation ∧ produces humanity salvation := ⟨principal divinity humanity salvation instrument work, work⟩

/-- ST III.49.1. Three accounts of remission. -/
theorem manifest_love_can_remove_a_fault_by_stirring_up_charity
    (E : Type)
    (believer : E)
    (apprehendsPassion awakenedCharity remission : E → Prop)
    (participation : apprehendsPassion believer)
    (love : ∀ x, apprehendsPassion x → awakenedCharity x)
    (forgiveness : ∀ x, awakenedCharity x → remission x)
    : remission believer := forgiveness believer (love believer participation)

/-- ST III.49.2. The limits of the adversary’s claim. -/
theorem an_execution_without_debt_undermines_the_claim_used_to_hold_debtors
    (E : Type)
    (christ : E)
    (possessedDebt punished deathWithoutDebt : E → Prop)
    (innocence : ¬ possessedDebt christ)
    (passion : punished christ)
    (definition : ∀ x, punished x → ¬ possessedDebt x → deathWithoutDebt x)
    : deathWithoutDebt christ := definition christ passion innocence

/-- ST III.49.3. Direct and indirect removal of penal liability. -/
theorem penal_liability_can_be_removed_by_satisfaction_or_by_removal_of_its_ground
    (E : Type)
    (person : E)
    (satisfaction offenseRemitted stillLiable : E → Prop)
    (relief : satisfaction person ∨ offenseRemitted person)
    (payment : ∀ x, satisfaction x → ¬ stillLiable x)
    (foundation : ∀ x, offenseRemitted x → ¬ stillLiable x)
    : ¬ stillLiable person := relief.elim (payment person) (foundation person)

/-- ST III.49.4. Reconciliation and the offering of charity. -/
theorem reconciliation_by_removing_offense_and_by_a_pleasing_offering_can_coincide
    (E : Type)
    (person : E)
    (offenseRemoved joinedToOffering reconciled : E → Prop)
    (remission : offenseRemoved person)
    (participation : joinedToOffering person)
    (favor : ∀ x, offenseRemoved x → joinedToOffering x → reconciled x)
    : reconciled person := favor person remission participation

/-- ST III.49.5. What the opening of the gate signifies. -/
theorem removal_of_both_barriers_makes_the_gate_open_under_the_stated_definition
    (E : Type)
    (person : E)
    (commonBar personalBar access : E → Prop)
    (redemption : ¬ commonBar person)
    (personalRemission : ¬ personalBar person)
    (gate : ∀ x, ¬ commonBar x → ¬ personalBar x → access x)
    : access person := gate person redemption personalRemission

/-- ST III.49.6. Merit and the exaltation of Christ. -/
theorem opposed_humiliation_and_exaltation_can_be_paired_by_respect
    (E F : Type)
    (christ : E)
    (ordeal honor : F)
    (bears awarded : E → F → Prop)
    (corresponding : F → F → Prop)
    (humiliation : bears christ ordeal)
    (justice : ∀ x y, bears x y → corresponding y honor → awarded x honor)
    (comparison : corresponding ordeal honor)
    : awarded christ honor := justice christ ordeal humiliation comparison

/-- ST III.50.1. The fittingness of Christ’s death. -/
theorem dying_and_rising_can_jointly_attest_the_truth_of_restored_life
    (E : Type)
    (christ : E)
    (trulyDied rises witnessesResurrection : E → Prop)
    (death : trulyDied christ)
    (rising : rises christ)
    (testimony : ∀ x, trulyDied x → rises x → witnessesResurrection x)
    : witnessesResurrection christ := testimony christ death rising

/-- ST III.50.2. The Word and the body after death. -/
theorem the_reason_for_retaining_the_assumed_flesh_does_not_cease_at_death
    (E : Type)
    (body : E)
    (unitedByGrace giftRevoked remainsUnited : E → Prop)
    (union : unitedByGrace body)
    (innocence : ¬ giftRevoked body)
    (permanence : ∀ x, unitedByGrace x → ¬ giftRevoked x → remainsUnited x)
    : remainsUnited body := permanence body union innocence

/-- ST III.50.3. Two unions surviving the separation. -/
theorem separation_of_soul_and_body_does_not_prevent_each_from_remaining_united_to_the_word
    (E : Type)
    (soul body word : E)
    (unitedTo : E → E → Prop)
    (separation : ¬ unitedTo soul body)
    (soulUnion : unitedTo soul word)
    (bodyUnion : unitedTo body word)
    : ¬ unitedTo soul body ∧ ∃ x, unitedTo soul x ∧ unitedTo body x := ⟨separation, ⟨word, soulUnion, bodyUnion⟩⟩

/-- ST III.50.4. Predication of man during the interval of death. -/
theorem death_excludes_actual_human_composition_during_the_interval
    (E : Type)
    (interval : E)
    (soulInformsBody humanWithoutQualification : E → Prop)
    (death : ¬ soulInformsBody interval)
    (hylomorphism : ∀ t, humanWithoutQualification t → soulInformsBody t)
    : ¬ humanWithoutQualification interval := fun h => death (hylomorphism interval h)

/-- ST III.50.5. In what respect the living and dead body are the same. -/
theorem one_hypostasis_can_persist_across_the_loss_of_living_organization
    (E F : Type)
    (living dead : E)
    (hypostasis : E → F)
    (animated : E → Prop)
    (subjectUnity : hypostasis living = hypostasis dead)
    (life : animated living)
    (death : ¬ animated dead)
    : hypostasis living = hypostasis dead ∧ living ≠ dead := ⟨subjectUnity, fun h => death (h ▸ life)⟩

/-- ST III.50.6. Death in becoming and death already accomplished. -/
theorem the_passage_into_death_and_the_state_of_separation_have_different_causal_descriptions
    (E : Type)
    (dying dead : E)
    (bearsSuffering privation instrumentallyEffective : E → Prop)
    (event : bearsSuffering dying)
    (terminalState : privation dead)
    (savingAct : ∀ x, bearsSuffering x → instrumentallyEffective x)
    : instrumentallyEffective dying ∧ privation dead := ⟨savingAct dying event, terminalState⟩

/-- ST III.51.1. The burial and the descent into the font. -/
theorem burial_as_a_sign_of_real_death_can_also_figure_baptism
    (E : Type)
    (burial : E)
    (indicatesDeath baptismalFigure : E → Prop)
    (witness : indicatesDeath burial)
    (sign : baptismalFigure burial)
    : ∃ x, indicatesDeath x ∧ baptismalFigure x := ⟨burial, witness, sign⟩

/-- ST III.51.2. The circumstances of burial. -/
theorem devotion_and_attestation_can_both_qualify_the_act_of_burial
    (E : Type)
    (burial : E)
    (witnessesDeath showsDevotion : E → Prop)
    (attestation : witnessesDeath burial)
    (service : showsDevotion burial)
    : ∃ x, witnessesDeath x ∧ showsDevotion x := ⟨burial, attestation, service⟩

/-- ST III.51.3. Death and further corruption. -/
theorem real_death_does_not_entail_the_putrefaction_that_normally_follows
    (E : Type)
    (body : E)
    (dead putrefies : E → Prop)
    (death : dead body)
    (preservation : ¬ putrefies body)
    : ¬ (∀ x, dead x → putrefies x) := fun h => preservation (h body death)

/-- ST III.51.4. Counting the time in the tomb. -/
theorem one_whole_day_and_two_nights_are_distinguished_from_three_whole_days
    (wholeDays nights : Nat)
    (tradition : wholeDays = 1)
    (nightCount : nights = 2)
    : wholeDays < 3 ∧ wholeDays + nights = 3 := by
  rw [tradition, nightCount]
  decide

end Aquinas.Tertia
