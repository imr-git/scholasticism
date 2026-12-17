import Scholasticism.Lombard.CreationAndImage
namespace Lombard

/-- II.20.1–6. The direct creation of the first adult and the natural birth of possible children have distinct conditions. -/
theorem innocent_birth_does_not_require_adult_stature {Person : Type}
    (child : Person)
    (innocent bornSmall adult : Person → Prop)
    (withoutSin : innocent child)
    (maternalBirth : bornSmall child)
    (stature : ∀ p, bornSmall p → ¬ adult p) :
    ¬ (∀ p, innocent p → adult p) := by
  exact fun universal => stature child maternalBirth (universal child withoutSin)

/-- II.21.1–8. Eve’s report is reconciled with the earlier singular by the proposed mediation of Adam. -/
theorem transmitted_command_binds_the_second_recipient {Person : Type}
    (adam eve : Person)
    (addressed bound : Person → Prop)
    (communicates : Person → Person → Prop)
    (original : addressed adam)
    (transmission : communicates adam eve)
    (norm : ∀ p q, addressed p → communicates p q → bound q)
    (distinct : eve ≠ adam) :
    bound eve ∧ ¬ (∀ p, bound p → p = adam) := by
  have obligation := norm adam eve original transmission
  exact ⟨obligation, fun onlyAdam => distinct (onlyAdam eve obligation)⟩

/-- II.22.1–6. Prior culpable pride blocks an unrestricted exculpation by ignorance. -/
theorem self_incurred_ignorance_does_not_excuse_as_such {Agent : Type}
    (subject : Agent)
    (deceived culpableSource excused : Agent → Prop)
    (error : deceived subject)
    (pride : culpableSource subject)
    (responsibility : ∀ p, culpableSource p → ¬ excused p) :
    ¬ (∀ p, deceived p → excused p) := by
  exact fun all => responsibility subject pride (all subject error)

/-- II.23.1–4. The scope of Adam’s initial knowledge is restricted by the unknown outcome of trial. -/
theorem knowledge_sufficient_for_obedience_is_not_prescience {Agent : Type}
    (adam : Agent)
    (knowsPrecept knowsMaker foreseesOwnFall : Agent → Prop)
    (command : knowsPrecept adam)
    (maker : knowsMaker adam)
    (future : ¬ foreseesOwnFall adam) :
    ¬ (∀ p, knowsPrecept p → knowsMaker p → foreseesOwnFall p) := by
  exact fun all => future (all adam command maker)

/-- II.24.6–13. Lombard distinguishes will to perform if able from actual opportunity and the ensuing deed. -/
theorem full_consent_can_precede_external_execution {Act : Type}
    (act : Act)
    (consents opportunity performs : Act → Prop)
    (intention : consents act)
    (obstacle : ¬ opportunity act)
    (necessity : ∀ a, performs a → opportunity a) :
    ∃ a, consents a ∧ ¬ performs a := by
  exact ⟨act, intention, fun h => obstacle (necessity act h)⟩

/-- II.24.1–10. A lower assent of delectation can occur without a higher election of the exterior act. -/
theorem two_offices_of_reason_can_differ_in_consent {Act : Type}
    (thought : Act)
    (delight decision : Act → Prop)
    (lower : delight thought)
    (noElection : ¬ decision thought) :
    ¬ (∀ a, delight a → decision a) := by
  exact fun transfer => noElection (transfer thought lower)

/-- II.25.1–9. The three freedoms must be distinguished across changes in moral state. -/
theorem freedom_from_coercion_persists_under_bondage {Agent : Type}
    (fallen : Agent)
    (voluntary uncoerced boundBySin freeOfSin : Agent → Prop)
    (choice : voluntary fallen)
    (nature : ∀ p, voluntary p → uncoerced p)
    (bondage : boundBySin fallen)
    (incompatibility : ∀ p, boundBySin p → ¬ freeOfSin p) :
    ∃ p, uncoerced p ∧ ¬ freeOfSin p := by
  exact ⟨fallen, nature fallen choice, incompatibility fallen bondage⟩

/-- II.26.1–9. Different occasions in the order of grace need not posit two intrinsic graces. -/
theorem prevenience_and_subsequence_do_not_form_a_circle {Stage : Type}
    (firstGift goodWill laterGift : Stage)
    (prior : Stage → Stage → Prop)
    (prevenient : prior firstGift goodWill)
    (subsequent : prior goodWill laterGift)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    (strict : ∀ x, ¬ prior x x) :
    firstGift ≠ laterGift := by
  intro same
  have ordered := transitive firstGift goodWill laterGift prevenient subsequent
  exact strict laterGift (same ▸ ordered)

/-- II.26.10–11. The Augustinian classification distinguishes free choice from the good use made of it. -/
theorem free_choice_fails_the_no_misuse_criterion {Good : Type}
    (choice : Good)
    (highest canMisuse : Good → Prop)
    (abuse : canMisuse choice)
    (criterion : ∀ g, highest g → ¬ canMisuse g) :
    ¬ highest choice := by
  exact fun h => criterion choice h abuse

/-- II.27.1–8. Track the gift’s causal priority and the priority proposed by an account in terms of antecedent merit. -/
theorem first_virtue_is_not_earned_by_its_own_first_exercise {Ground : Type}
    (gift exercise : Ground)
    (prior : Ground → Ground → Prop)
    (earnedByExercise : Prop)
    (capacity : prior gift exercise)
    (merit : earnedByExercise → prior exercise gift)
    (asymmetric : ∀ x y, prior x y → ¬ prior y x) :
    ¬ earnedByExercise := by
  exact fun h => asymmetric gift exercise capacity (merit h)

/-- II.28.1–4. Lombard’s response distinguishes free agency from independent sufficiency. -/
theorem meritorious_act_requires_consent_and_aid {Agent : Type}
    (merits consents helped : Agent → Prop)
    (voluntary : ∀ p, merits p → consents p)
    (grace : ∀ p, merits p → helped p) :
    (∀ p, merits p → consents p ∧ helped p) ∧ ¬ (∃ p, merits p ∧ ¬ helped p) := by
  constructor
  · exact fun p h => ⟨voluntary p h, grace p h⟩
  · rintro ⟨p, h, unaided⟩
    exact unaided (grace p h)

/-- II.29.1–6. A temporal distinction blocks the inference from Adam’s sinful act to a lifelong absence of virtue. -/
theorem loss_at_the_fall_does_not_exclude_prior_virtue {Stage : Type}
    (before fall : Stage)
    (virtuous : Stage → Prop)
    (original : virtuous before)
    (violation : ¬ virtuous fall) :
    before ≠ fall ∧ ¬ (∀ s, ¬ virtuous s) := by
  exact ⟨fun h => violation (h ▸ original), fun universal => universal before original⟩

end Lombard
