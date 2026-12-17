import Scholasticism.Aquinas.TheDoveTheFireAndThePurposeOfAVisibleSign

namespace Aquinas.Prima

/-- ST I. 43.8, arg. 1 The logical reach of a case about the Father. -/
theorem the_fathers_having_no_sender_or_source_does_not_alone_make_every_sender_the_source_of_the_one_sent
    (Person : Type)
    (father son spirit : Person)
    (sends sourceOf : Person → Person → Prop)
    (fatherData : (∀ p, ¬ sends p father) ∧ (∀ p, ¬ sourceOf p father))
    (sonData : sourceOf father son ∧ sends spirit son ∧ ¬ sourceOf spirit son)
    : ((∀ p, ¬ sends p father) ∧ (∀ p, ¬ sourceOf p father)) ∧ (sourceOf father son ∧ ¬ (∀ p q, sends p q → sourceOf p q)) := ⟨fatherData,sonData.1,fun law => sonData.2.2 (law _ _ sonData.2.1)⟩

/-- ST I. 43.8, arg. 2 Authority with respect to the person. -/
theorem grounding_the_senders_authority_in_the_origin_of_the_person_delivers_the_restricted_sense_of_sending
    (Person : Type)
    (sendsByOrigin authority sourceOf : Person → Person → Prop)
    (sending : ∀ p q, sendsByOrigin p q → authority p q)
    (ground : ∀ p q, authority p q → sourceOf p q)
    : (∀ p q, sendsByOrigin p q → sourceOf p q) ∧ (∀ p q, ¬ sourceOf p q → ¬ sendsByOrigin p q) := ⟨fun p q h => ground p q (sending p q h),fun p q n h => n (ground p q (sending p q h))⟩

/-- ST I. 43.8, arg. 3 Why an apostle cannot give the Spirit as principal. -/
theorem absence_of_origination_would_license_human_giving_only_if_it_were_the_sole_remaining_condition
    (Person : Type)
    (spirit apostle : Person)
    (nonSource gives prays : Person → Prop)
    (cases : nonSource spirit ∧ nonSource apostle)
    (ministry : prays apostle ∧ ¬ gives apostle)
    (proposed : gives spirit)
    : (gives spirit ∧ prays apostle ∧ ¬ gives apostle) ∧ ¬ (∀ p, nonSource p → gives p) := ⟨⟨proposed,ministry⟩,fun law => ministry.2 (law _ cases.2)⟩

/-- ST I. 43.8, s. c. The speaker of Isaiah 48:16. -/
theorem isaiahs_christological_speaker_supplies_a_sender_who_is_not_the_sons_personal_source
    (Person Kind : Type)
    (son spirit isaiah : Person)
    (christReading prophetReading : Kind)
    (speaker : Kind → Person)
    (sends sourceOf : Person → Person → Prop)
    (readings : speaker christReading = son ∧ speaker prophetReading = isaiah)
    (distinct : isaiah ≠ son)
    (witness : sends spirit (speaker christReading))
    (origin : ¬ sourceOf spirit son)
    : (sends spirit son ∧ ¬ (∀ p q, sends p q → sourceOf p q)) ∧ speaker prophetReading ≠ son := by
  have s : sends spirit son := readings.1 ▸ witness
  exact ⟨⟨s,fun rule => origin (rule _ _ s)⟩,fun e => distinct (readings.2.symm.trans e)⟩

/-- ST I. 43.8, co. Commission for preaching. -/
theorem the_restricted_account_reads_the_spirits_sending_with_reference_to_christs_human_preaching
    (Person Kind : Type)
    (son spirit : Person)
    (human divine : Kind)
    (commissioned : Person → Person → Kind → Prop)
    (sourceOf : Person → Person → Prop)
    (preaching : commissioned spirit son human)
    (origin : ¬ sourceOf spirit son)
    (restriction : ∀ p q, commissioned p q divine → sourceOf p q)
    : (commissioned spirit son human ∧ ¬ commissioned spirit son divine) ∧ human ≠ divine := by
  have excluded := fun h => origin (restriction _ _ h)
  exact ⟨⟨preaching,excluded⟩,fun eq => excluded (eq ▸ preaching)⟩

/-- ST I. 43.8, co. The cause of the effect by which the Son is sent. -/
theorem the_son_and_spirit_can_share_the_temporal_effect_that_constitutes_the_sons_mission_without_begetting_the_son
    (Person : Type)
    (father son spirit : Person)
    (formsHumanity sendsSon originatesSon : Person → Prop)
    (shared : formsHumanity spirit ∧ formsHumanity son)
    (effect : ∀ p, formsHumanity p → sendsSon p)
    (sources : originatesSon father ∧ ¬ originatesSon son ∧ ¬ originatesSon spirit)
    : (sendsSon spirit ∧ sendsSon son) ∧ (originatesSon father ∧ ¬ (∀ p, sendsSon p → originatesSon p)) := by
  have mission := Lombard.cooperation_in_forming_the_humanity_entails_cooperation_in_this_sending spirit son formsHumanity sendsSon shared.1 shared.2 effect
  exact ⟨mission,sources.1,fun general => sources.2.2 (general _ mission.1)⟩

/-- ST I. 43.8, co. The corresponding case of the Spirit. -/
theorem the_spirits_giving_of_himself_as_an_external_work_does_not_require_spiration_from_himself
    (Person Kind : Type)
    (father son spirit : Person)
    (giving : Kind)
    (performs : Person → Kind → Prop)
    (givenByWork : Kind → Person)
    (sourceOf : Person → Person → Prop)
    (act : performs father giving ∧ performs son giving)
    (common : ∀ w, performs father w → performs son w → performs spirit w)
    (gift : givenByWork giving = spirit)
    (origins : sourceOf father spirit ∧ sourceOf son spirit ∧ ¬ sourceOf spirit spirit)
    : (∃ w, performs spirit w ∧ givenByWork w = spirit) ∧ (sourceOf father spirit ∧ sourceOf son spirit ∧ ¬ sourceOf spirit spirit) := by
  exact ⟨Lombard.the_spirits_self_giving_follows_from_the_common_external_operation father son spirit giving performs givenByWork act common gift,origins⟩

/-- ST I. 43.8, co. Prayer, laying on of hands and the gift. -/
theorem a_minister_can_pray_for_the_gift_without_being_the_principal_cause_of_grace
    (Person : Type)
    (disciple : Person)
    (prays imposesHands principalCause givesAsPrincipal : Person → Prop)
    (ministry : prays disciple ∧ imposesHands disciple)
    (limit : ¬ principalCause disciple)
    (criterion : ∀ p, givesAsPrincipal p → principalCause p)
    : (prays disciple ∧ imposesHands disciple ∧ ¬ givesAsPrincipal disciple) ∧ ¬ (∀ p, imposesHands p → givesAsPrincipal p) := by
  have no := fun h => limit (criterion _ h)
  exact ⟨⟨ministry.1,ministry.2,no⟩,fun rule => no (rule _ ministry.2)⟩

end Aquinas.Prima
