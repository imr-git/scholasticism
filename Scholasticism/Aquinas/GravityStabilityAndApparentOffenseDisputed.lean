import Scholasticism.Aquinas.OccasionConsentAndTheObjectOfScandalDisputed

namespace Aquinas.GravityStabilityAndApparentOffenseDisputed

/-- II-II.43.4, arg. 1. The objection transfers the mortal gravity of opposition to charity to every instance called scandal. -/
theorem the_objection_from_opposition_to_charity_treats_the_complete_opposition_as_present_in_every_scandal
    {A : Type}
    (calledScandal contraryToCharity mortal : A → Prop)
    (universality : ∀ a, calledScandal a → contraryToCharity a)
    (gravity : ∀ a, contraryToCharity a → mortal a) :
    ∀ a, calledScandal a → mortal a := fun a h => gravity a (universality a h)

/-- II-II.43.4, arg. 2. The objection interprets the warning about the little ones in Matthew 18 as concerning eternal loss and uses its judgment about that loss as a criterion. -/
theorem jeromes_interpretation_of_the_warning_in_matthew_supports_a_gravity_judgment_for_the_case_envisaged
    {A : Type}
    (inText liableToEternalLoss mortal : A → Prop)
    (jerome : ∀ a, inText a → liableToEternalLoss a)
    (gravity : ∀ a, liableToEternalLoss a → mortal a) :
    ∀ a, inText a → mortal a := fun a h => gravity a (jerome a h)

/-- II-II.43.4, arg. 3. The objector invokes Paul on wounding a weak conscience and treats the offense against Christ as entailing the aversion characteristic of mortal sin. -/
theorem the_argument_from_first_corinthians_reads_an_offense_against_christ_as_an_unqualified_aversion_from_god
    {A : Type}
    (woundsConscience offendsChrist turnsFromGod mortal : A → Prop)
    (paul : ∀ a, woundsConscience a → offendsChrist a)
    (strengthening : ∀ a, offendsChrist a → turnsFromGod a)
    (gravity : ∀ a, turnsFromGod a → mortal a) :
    ∀ a, woundsConscience a → mortal a := fun a h => gravity a (strengthening a (paul a h))

/-- II-II.43.4, s. c.. The contrary argument describes a venial inducement as a case of scandal. It refutes the universal assertion of mortal gravity. -/
theorem a_venial_inducement_to_a_venial_fault_can_supply_the_contrary_argument_with_a_nonmortal_case
    {A : Type}
    (scandal venial mortal : A → Prop)
    (inducement : A)
    (caseOfScandal : scandal inducement)
    (degree : venial inducement)
    (distinction : ∀ a, venial a → ¬ mortal a) :
    ¬ (∀ a, scandal a → mortal a) := fun h => distinction inducement degree (h inducement caseOfScandal)

inductive Gravity where | venial | mortal deriving DecidableEq

def directGravity : Gravity → Gravity → Gravity
  | .mortal, _ => .mortal
  | .venial, means => means

/-- II-II.43.4, ad arg.. The joint reply relies on the distinctions in the response. In the stated two-grade model of direct inducement, a mortal intended fault or a mortal means suffices for the grave classification and only the two venial entries give the lesser result. -/
theorem the_reply_classifies_direct_active_scandal_by_both_the_intended_fault_and_the_act_chosen (intended means : Gravity) :
    (directGravity intended means = .mortal ↔ intended = .mortal ∨ means = .mortal) ∧
    (directGravity intended means = .venial ↔ intended = .venial ∧ means = .venial) := by
  cases intended <;> cases means <;> simp [directGravity]

/-- II-II.43.5, arg. 1. Matthew 16 supplies Christ’s address to Peter. The objection classifies this use as passive scandal in the restricted moral sense. -/
theorem the_objection_from_christs_words_to_peter_depends_on_reading_an_obstacle_as_actual_spiritual_defection
    {P : Type}
    (perfect namesObstacle passivelyScandalized : P → Prop)
    (christ : P)
    (perfection : perfect christ)
    (matthew : namesObstacle christ)
    (unrestrictedReading : ∀ p, namesObstacle p → passivelyScandalized p) :
    ∃ p, perfect p ∧ passivelyScandalized p := ⟨christ, perfection, unrestrictedReading christ matthew⟩

/-- II-II.43.5, arg. 2. First Thessalonians 2 supplies an impeded journey. The objection must include external obstruction under the interior disturbance meant by scandal. -/
theorem the_objection_from_pauls_delayed_visit_assimilates_an_outward_hindrance_to_movement_of_the_will
    {P : Type}
    (perfect obstructedInTravel movedFromGood : P → Prop)
    (paul : P)
    (status : perfect paul)
    (thessalonians : obstructedInTravel paul)
    (transfer : ∀ p, obstructedInTravel p → movedFromGood p) :
    ∃ p, perfect p ∧ movedFromGood p := ⟨paul, status, transfer paul thessalonians⟩

/-- II-II.43.5, arg. 3. The objector invokes First John on sin and the possibility of venial faults among the perfect. Applying this to scandal requires more than their common gravity. -/
theorem the_argument_from_venial_fault_requires_the_possibility_of_a_specifically_scandalous_venial_fault
    {A : Type}
    (venial inPerfectPerson passiveScandal : A → Prop)
    (motion : A)
    (instanceOfWeakness : venial motion ∧ inPerfectPerson motion)
    (scopeAssumption : ∀ a, venial a → passiveScandal a) :
    ∃ a, inPerfectPerson a ∧ passiveScandal a := ⟨motion, instanceOfWeakness.2, scopeAssumption motion instanceOfWeakness.1⟩

/-- II-II.43.5, s. c.. The contrary argument reads Jerome on Matthew 18 as assigning the disturbance to a spiritually little recipient and excluding it under the description of mature adherence. -/
theorem jeromes_gloss_distinguishes_spiritual_littleness_in_the_recipient_from_perfect_adherence
    {P : Type}
    (scandalized littleInThisRespect mature : P → Prop)
    (jerome : ∀ p, scandalized p → littleInThisRespect p)
    (distinction : ∀ p, mature p → ¬ littleInThisRespect p) :
    ∀ p, mature p → ¬ scandalized p := fun p h hs => distinction p h (jerome p hs)

/-- II-II.43.5, ad 1. The reply explicitly resumes the earlier interpretation of Matthew 16. An obstacle offered by Peter can be named without attributing to Christ a failure of will. -/
theorem peters_words_can_be_called_an_impediment_on_account_of_the_aim_of_his_affectionate_protest
    {A : Type}
    (motivatedByCare impedes calledScandalBroadly : A → Prop)
    (protest : A)
    (affection : motivatedByCare protest)
    (aim : impedes protest)
    (broadUse : ∀ a, impedes a → calledScandalBroadly a) :
    motivatedByCare protest ∧ calledScandalBroadly protest := Aquinas.OccasionConsentAndTheObjectOfScandalDisputed.peters_affectionate_objection_can_be_an_impediment_under_the_broader_use_of_scandal motivatedByCare impedes calledScandalBroadly protest affection aim broadUse

/-- II-II.43.5, ad 2. The reply reads Paul’s obstructed journey in light of Romans 8 on remaining in divine love. The two passages concern different effects. -/
theorem an_external_obstacle_to_pauls_travel_can_coexist_with_the_continuing_inward_direction_of_his_will
    {P : Type}
    (outwardlyHindered adheresToGod turnsFromGod : P → Prop)
    (paul : P)
    (journey : outwardlyHindered paul)
    (adherence : adheresToGod paul)
    (romans : ∀ p, adheresToGod p → ¬ turnsFromGod p) :
    outwardlyHindered paul ∧ ¬ turnsFromGod paul := ⟨journey, romans paul adherence⟩

/-- II-II.43.5, ad 3. Aquinas distinguishes weakness and an approximation to falling from an actual defection occasioned by another’s words or deeds. -/
theorem the_psalmists_nearly_moved_feet_allow_an_approach_to_a_fall_short_of_falling
    {A : Type}
    (nearFall actualFall : A → Prop)
    (episode : A)
    (psalm : nearFall episode)
    (stability : ¬ actualFall episode) :
    ¬ (∀ a, nearFall a → actualFall a) := fun h => stability (h episode psalm)

/-- II-II.43.6, arg. 1. Matthew 15 supplies a scandalized hearer. The objection assumes the recipient’s passive scandal requires active scandal on the part of the speaker. -/
theorem the_objection_from_the_pharisees_infers_fault_in_the_speaker_from_the_hearers_response
    {P : Type}
    (causesReaction culpablyGivesOccasion perfect : P → Prop)
    (speaker : P)
    (pharisees : causesReaction speaker)
    (status : perfect speaker)
    (inference : ∀ p, causesReaction p → culpablyGivesOccasion p) :
    ∃ p, perfect p ∧ culpablyGivesOccasion p := ⟨speaker, status, inference speaker pharisees⟩

/-- II-II.43.6, arg. 2. The objection reads Paul’s rebuke of Peter after Pentecost and the Gentiles’ reaction as proof of active scandal in a person described as perfect. -/
theorem the_objection_from_pauls_rebuke_in_galatians_takes_a_censurable_action_as_sufficient_for_active_scandal
    {P : Type}
    (receivedSpirit censurable culpablyScandalizes : P → Prop)
    (peter : P)
    (pentecost : receivedSpirit peter)
    (galatians : censurable peter)
    (sufficiency : ∀ p, censurable p → culpablyScandalizes p) :
    ∃ p, receivedSpirit p ∧ culpablyScandalizes p := ⟨peter, pentecost, sufficiency peter galatians⟩

/-- II-II.43.6, arg. 3. The objection uses venial fault both for acts of the perfect and for some active scandal. It needs a premise distributing the latter possibility to those agents. -/
theorem shared_venial_gravity_does_not_yield_a_common_instance_without_an_additional_distribution_premise
    {A : Type}
    (venial foundAmongPerfect activeScandal : A → Prop)
    (act : A)
    (possible : venial act ∧ activeScandal act)
    (distribution : ∀ a, venial a → foundAmongPerfect a) :
    ∃ a, foundAmongPerfect a ∧ activeScandal a := ⟨act, distribution act possible.1, possible.2⟩

/-- II-II.43.6, s. c.. The contrary argument treats active scandal as still less compatible with perfection than passive scandal and uses the previous exclusion. -/
theorem the_opposing_argument_transfers_an_exclusion_from_the_passive_to_the_more_incompatible_active_case
    {P : Type}
    (perfect admitsPassive admitsActive : P → Prop)
    (previous : ∀ p, perfect p → ¬ admitsPassive p)
    (comparison : ∀ p, admitsActive p → admitsPassive p) :
    ∀ p, perfect p → ¬ admitsActive p := fun p h ha => previous p h (comparison p ha)

/-- II-II.43.6, ad 1. The reply allows a person to give offense to themselves. The earlier counterexample to inferring active scandal from a passive response therefore applies. -/
theorem a_hearers_response_to_an_upright_deed_can_have_its_source_in_the_hearer
    {A : Type}
    (upright occasionTaken culpableOccasion : A → Prop)
    (deed : A)
    (rectitude : upright deed)
    (reaction : occasionTaken deed)
    (soundAct : ∀ a, upright a → ¬ culpableOccasion a) :
    occasionTaken deed ∧ ¬ culpableOccasion deed := Aquinas.CharityAndScandal.a_person_can_take_offense_at_anothers_good_act upright occasionTaken culpableOccasion deed rectitude reaction soundAct

/-- II-II.43.6, ad 2. Following Augustine and Paul, the reply grants Peter’s want of caution and the Gentiles’ response. It denies that this defect furnished adequate reason for their response. -/
theorem aquinas_can_grant_the_rebuke_of_peter_without_ascribing_the_full_gravity_supposed_by_the_objection
    {A : Type}
    (censurable adequateOccasion takenAsOccasion : A → Prop)
    (petersConduct : A)
    (galatians : censurable petersConduct)
    (gentiles : takenAsOccasion petersConduct)
    (limitedDefect : ¬ adequateOccasion petersConduct) :
    censurable petersConduct ∧ ¬ (∀ a, takenAsOccasion a → adequateOccasion a) := ⟨galatians, fun h => limitedDefect (h petersConduct gentiles)⟩

/-- II-II.43.6, ad 3. The reply distinguishes hidden first movements and slight outward faults. The earlier result on unexpressed thought directly handles the first branch. -/
theorem the_unexpressed_first_movement_cannot_supply_the_public_example_required_for_active_scandal
    {A : Type}
    (unexpressed perceptibleToOther givesExample : A → Prop)
    (movement : A)
    (hidden : unexpressed movement)
    (privacy : ∀ a, unexpressed a → ¬ perceptibleToOther a)
    (presentation : ∀ a, givesExample a → perceptibleToOther a) :
    ¬ givesExample movement := Aquinas.OccasionConsentAndTheObjectOfScandalDisputed.an_unexpressed_thought_cannot_function_as_an_outward_example_to_another unexpressed perceptibleToOther givesExample movement hidden privacy presentation

end Aquinas.GravityStabilityAndApparentOffenseDisputed
