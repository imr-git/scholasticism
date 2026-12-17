import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.Tertia

/-- ST III.27.1. Prenatal sanctification as an inference from fittingness. -/
theorem a_special_prenatal_privilege_is_inferred_by_comparison_with_the_precursors
    (E : Type)
    (mary jeremiah : E)
    (prenatalGrace : E → Prop)
    (greaterPrivilege : E → E → Prop)
    (prophet : prenatalGrace jeremiah)
    (comparison : greaterPrivilege mary jeremiah)
    (fittingness : ∀ x y, greaterPrivilege x y → prenatalGrace y → prenatalGrace x)
    : prenatalGrace mary := fittingness mary jeremiah comparison prophet

/-- ST III.27.2. The subject capable of sanctifying grace. -/
theorem sanctification_in_the_stated_sense_requires_a_rational_subject
    (E : Type)
    (beforeAnimation : E)
    (rationalSubject receivesSanctifyingGrace : E → Prop)
    (stage : ¬ rationalSubject beforeAnimation)
    (subjectRule : ∀ s, receivesSanctifyingGrace s → rationalSubject s)
    : ¬ receivesSanctifyingGrace beforeAnimation := fun h => stage (subjectRule beforeAnimation h)

/-- ST III.27.3. Binding and removing the inclination. -/
theorem restraint_of_a_disposition_and_its_removal_are_distinct
    (E : Type)
    (early later : E)
    (dispositionPresent issuesInFault removed : E → Prop)
    (first : dispositionPresent early)
    (binding : ¬ issuesInFault early)
    (laterGift : removed later)
    (removalRule : ∀ x, removed x → ¬ dispositionPresent x)
    : (dispositionPresent early ∧ ¬ issuesInFault early) ∧ ¬ dispositionPresent later := ⟨⟨first, binding⟩, removalRule later laterGift⟩

/-- ST III.27.4. Election and preparation. -/
theorem the_preparation_for_divine_motherhood_excludes_actual_fault_in_the_proposed_account
    (E : Type)
    (mary : E)
    (chosenMother fittinglyPrepared commitsActualFault : E → Prop)
    (election : chosenMother mary)
    (preparation : ∀ x, chosenMother x → fittinglyPrepared x)
    (congruity : ∀ x, fittinglyPrepared x → ¬ commitsActualFault x)
    : ¬ commitsActualFault mary := congruity mary (preparation mary election)

/-- ST III.27.5. The source of grace and degrees of participation. -/
theorem proximity_to_christ_as_source_of_grace_orders_the_compared_participations
    (E : Type)
    (mary other : E)
    (closerToChrist fullerGrace : E → E → Prop)
    (motherhood : closerToChrist mary other)
    (participation : ∀ x y, closerToChrist x y → fullerGrace x y)
    : fullerGrace mary other := participation mary other motherhood

/-- ST III.27.6. Jeremiah and John. -/
theorem a_prenatal_sign_requires_interpretation_before_it_can_establish_sanctification
    (E : Type)
    (john : E)
    (prenatalSign expresslyPromisedSpirit propheticGrace sanctified : E → Prop)
    (leap : prenatalSign john)
    (prophecy : expresslyPromisedSpirit john)
    (interpretation : ∀ x, prenatalSign x → expresslyPromisedSpirit x → propheticGrace x)
    (gift : ∀ x, propheticGrace x → sanctified x)
    : sanctified john := gift john (interpretation john leap prophecy)

/-- ST III.28.1. Virginal conception as exemplar. -/
theorem the_exemplar_of_spiritual_birth_unites_a_virginal_source_and_a_real_birth
    (E : Type)
    (birth : E)
    (virginal bodilyBirth signifiesEcclesialBirth : E → Prop)
    (confession : virginal birth)
    (humanity : bodilyBirth birth)
    (exemplar : ∀ x, virginal x → bodilyBirth x → signifiesEcclesialBirth x)
    : signifiesEcclesialBirth birth := exemplar birth confession humanity

/-- ST III.28.2. Virginity in giving birth. -/
theorem the_restorer_of_integrity_is_fittingly_born_without_impairing_maternal_integrity
    (E : Type)
    (birth : E)
    (missionOfHealing honorsMother fittinglyPreservesIntegrity : E → Prop)
    (reparation : missionOfHealing birth)
    (honor : honorsMother birth)
    (congruity : ∀ x, missionOfHealing x → honorsMother x → fittinglyPreservesIntegrity x)
    : fittinglyPreservesIntegrity birth := congruity birth reparation honor

/-- ST III.28.3. Perpetual virginity. -/
theorem an_exclusive_dedication_is_inconsistent_with_the_proposed_subsequent_use
    (E : Type)
    (mary : E)
    (dedicatedExclusively subsequentIntercourse : E → Prop)
    (dedication : dedicatedExclusively mary)
    (reverence : ∀ x, dedicatedExclusively x → ¬ subsequentIntercourse x)
    : ¬ subsequentIntercourse mary := reverence mary dedication

/-- ST III.28.4. Desire, conditional resolve and a common vow. -/
theorem a_prior_desire_and_a_later_joint_vow_are_compatible
    (E : Type)
    (earlier later : E)
    (desiresVirginity unconditionalVow jointVow : E → Prop)
    (priorDesire : desiresVirginity earlier)
    (reserve : ¬ unconditionalVow earlier)
    (commitment : jointVow later)
    (vowRule : ∀ x, jointVow x → unconditionalVow x)
    : (desiresVirginity earlier ∧ ¬ unconditionalVow earlier) ∧ unconditionalVow later := ⟨⟨priorDesire, reserve⟩, vowRule later commitment⟩

/-- ST III.29.1. Reasons for the betrothal. -/
theorem virginity_and_betrothal_can_jointly_honor_two_states
    (E : Type)
    (mary : E)
    (virgin betrothed honorsVirginity honorsMarriage : E → Prop)
    (integrity : virgin mary)
    (covenant : betrothed mary)
    (first : ∀ x, virgin x → honorsVirginity x)
    (second : ∀ x, betrothed x → honorsMarriage x)
    : honorsVirginity mary ∧ honorsMarriage mary := ⟨first mary integrity, second mary covenant⟩

/-- ST III.29.2. The first perfection of a marriage. -/
theorem a_real_conjugal_bond_can_exist_without_its_subsequent_bodily_exercise
    (E : Type)
    (marriage : E)
    (joinedInConsent trueBond consummated : E → Prop)
    (covenant : joinedInConsent marriage)
    (firstPerfection : ∀ x, joinedInConsent x → trueBond x)
    (absenceOfUse : ¬ consummated marriage)
    : trueBond marriage ∧ ¬ consummated marriage := ⟨firstPerfection marriage covenant, absenceOfUse⟩

/-- ST III.30.1. Why seek an answer from Mary. -/
theorem announcing_a_mission_allows_understanding_to_precede_voluntary_assent
    (E : Type)
    (mary : E)
    (receivesMessage understandsMission ableToAssentKnowingly : E → Prop)
    (announcement : receivesMessage mary)
    (knowledge : ∀ x, receivesMessage x → understandsMission x)
    (will : ∀ x, understandsMission x → ableToAssentKnowingly x)
    : ableToAssentKnowingly mary := will mary (knowledge mary announcement)

/-- ST III.30.2. The angelic messenger. -/
theorem angelic_mediation_connects_the_sender_to_the_recipient
    (E : Type)
    (god angel mary : E)
    (sendsAnnouncer bearsMessageTo : E → E → Prop)
    (mission : sendsAnnouncer god angel)
    (recipient : bearsMessageTo angel mary)
    : ∃ messenger, sendsAnnouncer god messenger ∧ bearsMessageTo messenger mary := ⟨angel, mission, recipient⟩

/-- ST III.30.3. Why the messenger is seen. -/
theorem a_visible_annunciation_fits_the_news_of_a_visible_incarnation
    (E : Type)
    (apparition : E)
    (perceptible announcesBodilyAdvent fittingSign : E → Prop)
    (appearance : perceptible apparition)
    (message : announcesBodilyAdvent apparition)
    (congruity : ∀ x, perceptible x → announcesBodilyAdvent x → fittingSign x)
    : fittingSign apparition := congruity apparition appearance message

/-- ST III.30.4. The three aims in Luke’s narrative. -/
theorem the_order_of_the_announcement_prepares_the_final_assent
    (E : Type)
    (greeting instruction assurance : E)
    (precedes : E → E → Prop)
    (attention : precedes greeting instruction)
    (consent : precedes instruction assurance)
    (transitive : ∀ x y z, precedes x y → precedes y z → precedes x z)
    : precedes greeting assurance := transitive greeting instruction assurance attention consent

end Aquinas.Tertia
