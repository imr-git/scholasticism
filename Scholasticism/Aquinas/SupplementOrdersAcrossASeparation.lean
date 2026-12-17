import Scholasticism.Aquinas.SupplementEpiscopalCommission

import Scholasticism.Lombard.GradesOfMinistryAndSimonyArguments

namespace Aquinas.Supplement

/-- ST Suppl. 38.2. Comparison with binding and loosing (objection 1). -/
theorem the_loss_of_absolving_jurisdiction_excludes_ordination_only_if_the_greater_power_presupposes_this_lesser_power
    (E : Type)
    (bishop : E)
    (canAbsolve canOrdain : E → Prop)
    (loss : ¬ canAbsolve bishop)
    (orderOfPowers : ∀ x, canOrdain x → canAbsolve x)
    : ¬ canOrdain bishop := fun h => loss (orderOfPowers bishop h)

/-- ST Suppl. 38.2. An episcopal power and a new character (objection 2). -/
theorem absence_of_a_further_character_excludes_persistence_only_if_no_other_consecrated_power_can_persist
    (E : Type)
    (episcopacy : E)
    (furtherCharacter persists : E → Prop)
    (noNewCharacter : ¬ furtherCharacter episcopacy)
    (exclusivity : ∀ x, persists x → furtherCharacter x)
    : ¬ persists episcopacy := fun h => noNewCharacter (exclusivity episcopacy h)

/-- ST Suppl. 38.2. An expelled member and the community’s offices (objection 3). -/
theorem the_civil_rule_for_expelled_members_excludes_conferral_only_if_valid_conferral_equals_authorized_allocation_of_office
    (E : Type)
    (minister : E)
    (expelled allocatesOffice canConfer : E → Prop)
    (separation : expelled minister)
    (civilRule : ∀ x, expelled x → ¬ allocatesOffice x)
    (assimilation : ∀ x, canConfer x → allocatesOffice x)
    : ¬ canConfer minister := fun h => civilRule minister separation (assimilation minister h)

/-- ST Suppl. 38.2. Connection to Christ’s Passion (objection 4). -/
theorem failure_of_two_supposed_connections_to_the_passion_excludes_efficacy_only_if_they_exhaust_the_possible_connections
    (E : Type)
    (minister : E)
    (byPersonalFaith byChurchFaith linkedToPassion effective : E → Prop)
    (disconnection : ¬ byPersonalFaith minister ∧ ¬ byChurchFaith minister)
    (branches : ∀ x, linkedToPassion x → byPersonalFaith x ∨ byChurchFaith x)
    (source : ∀ x, effective x → linkedToPassion x)
    : ¬ effective minister := fun h => (branches minister (source minister h)).elim disconnection.1 disconnection.2

/-- ST Suppl. 38.2. An apparently fruitless blessing (objection 5). -/
theorem the_claim_that_a_blessing_becomes_a_curse_would_exclude_valid_orders_if_it_negated_the_first_effect
    (E : Type)
    (rite : E)
    (givesValidBlessing confersOrders : E → Prop)
    (readingAuthorities : ¬ givesValidBlessing rite)
    (essential : ∀ x, confersOrders x → givesValidBlessing x)
    : ¬ confersOrders rite := fun h => readingAuthorities (essential rite h)

/-- ST Suppl. 38.2. Practice on reconciliation (contrary argument 1). -/
theorem a_reconciled_bishop_who_is_not_consecrated_again_supports_the_persistence_of_his_power
    (E : Type)
    (bishop : E)
    (reconsecrated lostOrdainingPower : E → Prop)
    (observed : ¬ reconsecrated bishop)
    (remedy : ∀ x, lostOrdainingPower x → reconsecrated x)
    : ¬ lostOrdainingPower bishop := fun h => observed (remedy bishop h)

/-- ST Suppl. 38.2. The greater power of conferring orders (contrary argument 2). -/
theorem persistence_of_orders_counting_against_loss_of_the_greater_power_needs_a_monotonicity_premise
    (E : Type)
    (ordainingPower powerOfOrder : E)
    (higher : E → E → Prop)
    (lostBySeparation : E → Prop)
    (priority : higher ordainingPower powerOfOrder)
    (persists : ¬ lostBySeparation powerOfOrder)
    (comparison : ∀ x y, higher x y → lostBySeparation x → lostBySeparation y)
    : ¬ lostBySeparation ordainingPower := fun h => persists (comparison ordainingPower powerOfOrder priority h)

/-- ST Suppl. 38.2. Outward service and inward agency (contrary argument 3). -/
theorem the_retained_external_ministry_of_baptism_supports_ordination_under_a_shared_account_of_divine_interior_action
    (E : Type)
    (baptism orders : E)
    (externalService remainsAvailable : E → Prop)
    (ministries : externalService baptism ∧ externalService orders)
    (baptismalPower : remainsAvailable baptism)
    (analogy : ∀ x y, externalService x → externalService y → remainsAvailable x → remainsAvailable y)
    : remainsAvailable orders := analogy baptism orders ministries.1 ministries.2 baptismalPower

inductive ViewOfSeparatedConferral where
  | firstLoss | secondFullEffects | thirdRecipientObstacle | fourthFirstGenerationOnly
  deriving DecidableEq

/-- Does the original bishop retain power? Does a succeeding bishop receive power?
    Is grace affirmed in the ordinary prohibited reception under discussion? -/
def separatedConferralAnswers : ViewOfSeparatedConferral → Bool × Bool × Option Bool
  | .firstLoss => (false, false, none)
  | .secondFullEffects => (true, true, some true)
  | .thirdRecipientObstacle => (true, true, some false)
  | .fourthFirstGenerationOnly => (true, false, none)

theorem only_the_third_of_the_four_reported_views_affirms_transmission_while_excluding_fruit_in_the_prohibited_case
    (view : ViewOfSeparatedConferral) :
    (separatedConferralAnswers view = (true, true, some false) ↔ view = .thirdRecipientObstacle) ∧
    ((separatedConferralAnswers view).1 = true ∧ (separatedConferralAnswers view).2.1 = false ↔
      view = .fourthFirstGenerationOnly) := by
  cases view <;> decide

/-- ST Suppl. 38.2. Why the fourth position fails. -/
theorem a_genuine_consecration_transmits_the_power_that_accompanies_it_even_across_two_generations
    (E : Type)
    (first second third : E)
    (hasPower : E → Prop)
    (confersAccordingToRite genuineConsecration : E → E → Prop)
    (original : hasPower first)
    (succession : confersAccordingToRite first second ∧ confersAccordingToRite second third)
    (efficacy : ∀ x y, hasPower x → confersAccordingToRite x y → genuineConsecration x y)
    (conferral : ∀ x y, genuineConsecration x y → hasPower y)
    : hasPower second ∧ hasPower third := by
  have middle := conferral first second (efficacy first second original succession.1)
  exact ⟨middle, conferral second third (efficacy second third middle succession.2)⟩

/-- ST Suppl. 38.2. Absolution and jurisdiction (reply 1). -/
theorem absolution_can_fail_for_want_of_jurisdiction_even_where_a_power_of_orders_remains
    (E : Type)
    (minister : E)
    (jurisdiction canAbsolve hasOrders : E → Prop)
    (communion : ¬ jurisdiction minister)
    (keys : ∀ x, canAbsolve x → jurisdiction x)
    (character : hasOrders minister)
    : hasOrders minister ∧ ¬ canAbsolve minister := ⟨character, fun h => communion (keys minister h)⟩

/-- ST Suppl. 38.2. Persistence beyond the name character (reply 2). -/
theorem a_power_conferred_by_consecration_can_persist_without_being_named_a_character
    (E : Type)
    (episcopacy : E)
    (conferredByConsecration enduring calledCharacter : E → Prop)
    (consecration : conferredByConsecration episcopacy)
    (persistence : ∀ x, conferredByConsecration x → enduring x)
    (distinction : ¬ calledCharacter episcopacy)
    : enduring episcopacy ∧ ¬ calledCharacter episcopacy := ⟨persistence episcopacy consecration, distinction⟩

/-- ST Suppl. 38.2. A grade and its lawful use (reply 3). -/
theorem a_recipient_can_hold_the_grade_without_receiving_licence_to_exercise_it
    (E : Type)
    (recipient : E)
    (receivesOrder licitExercise : E → Prop)
    (grade : receivesOrder recipient)
    (prohibition : ¬ licitExercise recipient)
    : ¬ (∀ x, receivesOrder x → licitExercise x) := fun h => prohibition (h recipient grade)

/-- ST Suppl. 38.2. Connection through the Church’s form (reply 4). -/
theorem ecclesial_form_can_supply_the_relevant_connection_even_when_personal_communion_is_absent
    (E : Type)
    (minister : E)
    (personallyInCommunion keepsChurchForm linkedToPassion : E → Prop)
    (separation : ¬ personallyInCommunion minister)
    (rite : keepsChurchForm minister)
    (connection : ∀ x, keepsChurchForm x → linkedToPassion x)
    : ¬ personallyInCommunion minister ∧ linkedToPassion minister := ⟨separation, connection minister rite⟩

/-- ST Suppl. 38.2. The effect at issue in the authorities (reply 5). -/
theorem reference_to_the_ultimate_effect_leaves_valid_conferral_compatible_with_the_recipients_obstacle
    (E : Type)
    (act : E)
    (validRite prohibitedReceipt obstacle receivesGrace : E → Prop)
    (validity : validRite act)
    (reception : prohibitedReceipt act)
    (obstacleRule : ∀ x, prohibitedReceipt x → obstacle x)
    (fruit : ∀ x, receivesGrace x → ¬ obstacle x)
    : validRite act ∧ ¬ receivesGrace act := valid_reception_and_fruit_can_be_separated_by_an_obstacle E act validRite prohibitedReceipt obstacle receivesGrace validity reception obstacleRule fruit

/-- Supplement 38.2 co., drawn from Scriptum IV.25 q.1 a.2 co. (CT 19082).
    The fourth position reported at Lombard IV.25 c.1, pl-l4d25c1-d1e263,
    and Aquinas's refutation judge the power of the same successor differently. -/
theorem the_fourth_report_and_the_commentarys_reply_give_opposite_judgments_about_the_power_of_the_same_successor {Minister : Type} (first successor next : Minister)
    (ordainedInUnity outside fourthPower givesGrace commentaryPower : Minister → Prop)
    (promotion genuine : Minister → Minister → Prop)
    (insideFirst : ordainedInUnity first) (separatedFirst : outside first)
    (outsideOrigin : ¬ ordainedInUnity successor) (separatedSuccessor : outside successor)
    (retention : ∀ x, ordainedInUnity x → outside x → fourthPower x)
    (denial : ∀ x, ¬ ordainedInUnity x → outside x → ¬ fourthPower x)
    (grace : ∀ x, givesGrace x → fourthPower x)
    (sharedFirst : fourthPower first → commentaryPower first)
    (succession : promotion first successor ∧ promotion successor next)
    (efficacy : ∀ x y, commentaryPower x → promotion x y → genuine x y)
    (transmission : ∀ x y, genuine x y → commentaryPower y) :
    (fourthPower first ∧ commentaryPower first) ∧
      (¬ fourthPower successor ∧ ¬ givesGrace successor ∧ commentaryPower successor) ∧
      commentaryPower next ∧ ¬ (∀ p, fourthPower p ↔ commentaryPower p) := by
  have reported := Lombard.the_fourth_schools_first_bishop_and_his_successor_disagree_with_unrestricted_transmission_of_the_power
    first successor ordainedInUnity outside fourthPower givesGrace promotion insideFirst
    separatedFirst outsideOrigin separatedSuccessor retention denial grace succession.1
  have firstInCommentary := sharedFirst reported.1.1
  have transmitted := a_genuine_consecration_transmits_the_power_that_accompanies_it_even_across_two_generations
    Minister first successor next commentaryPower promotion genuine firstInCommentary
    succession efficacy transmission
  exact ⟨⟨reported.1.1, firstInCommentary⟩, ⟨reported.1.2.1, reported.1.2.2, transmitted.1⟩,
    transmitted.2, fun same => reported.1.2.1 ((same successor).2 transmitted.1)⟩

end Aquinas.Supplement
