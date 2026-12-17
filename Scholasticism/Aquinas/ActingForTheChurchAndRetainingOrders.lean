import Scholasticism.Aquinas.MinisterialFaultAndTheDifferentEfficaciesOfPrayer

namespace Aquinas.ActingForTheChurchAndRetainingOrders

/-- III.82.7, arg. 1. The objection takes truth as a condition of effecting the sacrament. This yields its conclusion once the location of true sacrifice is restricted to ecclesial communion. -/
theorem the_inference_from_leos_denial_of_true_sacrifice_outside_the_church_depends_on_what_the_word_true_qualifies
    {P : Type}
    (priest : P)
    (inCommunion trueSacrifice effects : P → Prop)
    (division : ¬ inCommunion priest)
    (scope : ∀ p, trueSacrifice p → inCommunion p)
    (sense : ∀ p, effects p → trueSacrifice p) :
    ¬ effects priest := fun h => division (scope _ (sense _ h))

/-- III.82.7, ad 1. Aquinas expressly recalls the sinner who eats sacramentally without eating spiritually. Applied to the offering, the two senses allow the reality of the sacrament and the loss of its spiritual fruit to stand together. -/
theorem the_difference_between_sacramental_reception_and_its_spiritual_fruit_supplies_two_senses_of_true_sacrifice
    {P : Type}
    (priest : P)
    (sacramental fruitful rightlyOffered : P → Prop)
    (reality : sacramental priest)
    (illicit : ¬ rightlyOffered priest)
    (condition : ∀ p, fruitful p → rightlyOffered p) :
    (sacramental priest ∧ ¬ fruitful priest) ∧ ¬ (∀ p, sacramental p → fruitful p) := Aquinas.TheObjectReceivedAndTheProfessionMade.augustines_condition_of_formed_faith_restricts_spiritual_eating_without_excluding_every_sacramental_reception priest sacramental fruitful rightlyOffered reality illicit condition

/-- III.82.7, arg. 2. The objection connects the reception of returning Arian clergy in the text attributed to Innocent with a necessary condition of consecrating. -/
theorem refusing_to_admit_a_returning_cleric_in_priestly_dignity_entails_his_incapacity_only_if_every_effective_minister_is_so_admitted
    {P : Type}
    (cleric : P)
    (admittedWithDignity consecrates : P → Prop)
    (refusal : ¬ admittedWithDignity cleric)
    (criterion : ∀ p, consecrates p → admittedWithDignity p) :
    ¬ consecrates cleric := fun h => refusal (criterion _ h)

/-- III.82.7, ad 2. Aquinas interprets the concession of baptism in terms of lawful administration in necessity. He applies a different rule to the Eucharist even where priestly capacity is retained. -/
theorem the_permission_to_baptize_in_necessity_supplies_an_exception_in_exercise_with_no_corresponding_permission_to_celebrate
    {P : Type}
    (priest : P)
    (separated necessity mayBaptize mayCelebrate : P → Prop)
    (division : separated priest)
    (urgent : necessity priest)
    (baptism : ∀ p, separated p → necessity p → mayBaptize p)
    (restriction : ∀ p, separated p → ¬ mayCelebrate p) :
    (mayBaptize priest ∧ ¬ mayCelebrate priest) ∧ ¬ (∀ p, mayBaptize p → mayCelebrate p) := by
  have yes := baptism _ division urgent
  have no := restriction _ division
  exact ⟨⟨yes,no⟩,fun h => no (h _ yes)⟩

/-- III.82.7, arg. 3. Lombard IV.13 c.1 gives the plural offerimus and distinguishes the other sacraments. The objection likewise transfers the capacity to speak for the Church from the prayers to the consecration. -/
theorem the_plural_offering_argument_reaches_the_eucharist_only_by_making_ecclesial_representation_necessary_to_consecration
    {A : Type}
    (attempt baptism : A)
    (canOffer speaksForChurch outside otherValid : A → Prop)
    (severed : outside attempt)
    (agency : ∀ a, canOffer a → speaksForChurch a)
    (exclusion : ∀ a, outside a → ¬ speaksForChurch a)
    (beyond : outside baptism)
    (gift : otherValid baptism) :
    ¬ canOffer attempt ∧ ¬ (∀ a, outside a → ¬ otherValid a) := Lombard.the_plural_offering_restricts_a_severed_minister_only_on_the_premise_of_acting_in_the_person_of_the_church attempt baptism canOffer speaksForChurch outside otherValid severed agency exclusion beyond gift

/-- III.82.7, ad 3. In the consecration the priest represents Christ by orders. Public prayer, however, claims to speak for the Church in whose unity the celebrant ought to stand. -/
theorem orders_can_ground_the_consecration_while_separation_deprives_the_public_petition_of_its_ecclesial_ground
    {P : Type}
    (priest : P)
    (ordered united representsChrist consecrates publicPrayerEffective : P → Prop)
    (standing : ordered priest)
    (division : ¬ united priest)
    (commission : ∀ p, ordered p → representsChrist p)
    (action : ∀ p, representsChrist p → consecrates p)
    (voice : ∀ p, publicPrayerEffective p → united p) :
    consecrates priest ∧ ¬ publicPrayerEffective priest := ⟨action _ (commission _ standing),fun h => division (voice _ h)⟩

/-- III.82.7, s. c.. Augustine supplies a case where an ordained minister rejoins communion and the Church withholds exercise. Lombard IV.25 transmits the same witness. The assigned power of consecration follows the retained ordination. -/
theorem the_intact_ordination_of_a_reconciled_minister_supports_capacity_even_when_the_exercise_of_his_former_office_is_withheld
    {P : Type}
    (returning : P)
    (retained exercise repeatOrders consecratesValidly : P → Prop)
    (continuity : retained returning)
    (discipline : ¬ exercise returning)
    (integrity : ∀ p, retained p → ¬ repeatOrders p)
    (office : ∀ p, retained p → consecratesValidly p) :
    (consecratesValidly returning ∧ ¬ repeatOrders returning) ∧ ¬ (∀ p, retained p → exercise p) := by
  have h := Lombard.retained_ordination_is_compatible_with_being_denied_the_exercise_of_an_office_after_return returning retained exercise repeatOrders continuity discipline integrity
  exact ⟨⟨office _ continuity,h.1⟩,h.2⟩

/-- III.82.7, co.. Aquinas distinguishes two histories of ordination. The former minister acquired orders rightly, the latter received them illicitly. Separation at the time of exercise affects both. -/
theorem those_ordained_before_and_after_separation_can_share_a_power_and_its_unlawful_exercise_while_differing_in_the_manner_of_acquisition
    {P : Type}
    (earlier later : P)
    (ordered separated receivedRightly permitted retainsPower : P → Prop)
    (orders : ordered earlier ∧ ordered later)
    (division : separated earlier ∧ separated later)
    (origins : receivedRightly earlier ∧ ¬ receivedRightly later)
    (character : ∀ p, ordered p → retainsPower p)
    (discipline : ∀ p, separated p → ¬ permitted p) :
    (retainsPower earlier ∧ ¬ permitted earlier) ∧ (retainsPower later ∧ ¬ permitted later) ∧ earlier ≠ later := by
  have a := Aquinas.Tertia.loss_of_communion_can_remove_permission_while_leaving_a_sacramental_power P earlier ordered separated permitted retainsPower orders.1 division.1 character discipline
  have b := Aquinas.Tertia.loss_of_communion_can_remove_permission_while_leaving_a_sacramental_power P later ordered separated permitted retainsPower orders.2 division.2 character discipline
  exact ⟨a,b,fun eq => origins.2 (eq ▸ origins.1)⟩

/-- III.82.8, arg. 1. The first objection construes the canon as a proposition denying the former power and retaining the latter. The reply challenges that construction. -/
theorem an_asserted_loss_of_power_would_exclude_the_degraded_priest_from_consecrating_without_excluding_his_baptizing
    {P : Type}
    (priest : P)
    (power consecrates baptizes : P → Prop)
    (purportedCanon : ¬ power priest ∧ baptizes priest)
    (office : ∀ p, consecrates p → power p) :
    ¬ consecrates priest ∧ baptizes priest := ⟨fun h => purportedCanon.1 (office _ h),purportedCanon.2⟩

/-- III.82.8, ad 1. Aquinas classifies the cited words by their context as an inquiry. Asking about loss supplies no answer. Two assessments sharing the inquiry and differing on loss expose the missing premise. -/
theorem the_canonical_question_is_compatible_with_opposite_answers_until_an_answer_is_supplied
    {R : Type}
    (first second : R)
    (asks affirmsLoss : R → Prop)
    (sameQuestion : asks first ∧ asks second)
    (answers : affirmsLoss first ∧ ¬ affirmsLoss second) :
    ¬ (∀ r, asks r → affirmsLoss r) ∧ ¬ (∀ r, asks r → ¬ affirmsLoss r) := ⟨fun h => answers.2 (h _ sameQuestion.2),fun h => h _ sameQuestion.1 answers.1⟩

/-- III.82.8, arg. 2. The objection moves from ordination by the bishop to a power of reversal. The maxim about giving and removing carries the inference. -/
theorem the_inference_from_bishop_as_giver_to_bishop_as_remover_needs_a_rule_covering_an_instrumental_giver
    {P : Type}
    (bishop : P)
    (ordains administersGift canRevoke : P → Prop)
    (ordination : ordains bishop)
    (giver : ∀ p, ordains p → administersGift p)
    (maxim : ∀ p, administersGift p → canRevoke p) :
    canRevoke bishop := maxim _ (giver _ ordination)

/-- III.82.8, ad 2. The reply treats God as principal giver, comparing the resistance of baptismal character to revocation by the baptizer and citing Matthew 19 on what God joins. -/
theorem the_bishop_as_instrument_in_conferring_orders_need_not_be_able_to_revoke_what_he_confers
    {P : Type}
    (bishop : P)
    (confersAsInstrument principal canRevoke : P → Prop)
    (instrument : confersAsInstrument bishop)
    (source : ¬ principal bishop)
    (limit : ∀ p, canRevoke p → principal p) :
    (confersAsInstrument bishop ∧ ¬ canRevoke bishop) ∧ ¬ (∀ p, confersAsInstrument p → canRevoke p) := by
  have no : ¬ canRevoke bishop := fun h => source (limit _ h)
  exact ⟨⟨instrument,no⟩,fun h => no (h _ instrument)⟩

/-- III.82.8, arg. 3. The alternatives are loss of power and loss of exercise alone. The objector excludes the latter on the ground that it would leave degradation indistinguishable from excommunication. -/
theorem the_objection_concludes_loss_of_power_by_excluding_the_alternative_that_degradation_removes_only_its_exercise
    {P : Type}
    (priest : P)
    (losesPower onlyExercise samePenalty : P → Prop)
    (alternatives : losesPower priest ∨ onlyExercise priest)
    (collapse : ∀ p, onlyExercise p → samePenalty p)
    (difference : ¬ samePenalty priest) :
    losesPower priest := alternatives.elim id (fun h => False.elim (difference (collapse _ h)))

/-- III.82.8, ad 3. Excommunication is medicinal until correction. Degradation removes exercise as a lasting condemnation. Common present deprivation leaves this difference intact. -/
theorem the_duration_assigned_to_the_loss_of_exercise_distinguishes_two_censures_even_when_both_withhold_exercise_now
    {C : Type}
    (excommunication degradation : C)
    (withholdsNow temporary : C → Prop)
    (common : withholdsNow excommunication ∧ withholdsNow degradation)
    (medicinal : temporary excommunication)
    (lasting : ¬ temporary degradation) :
    (withholdsNow excommunication ∧ withholdsNow degradation) ∧ excommunication ≠ degradation := ⟨common,fun eq => lasting (eq ▸ medicinal)⟩

/-- III.82.8, s. c.. Aquinas takes Augustine’s argument from apostates returning without rebaptism and applies the same restoration test to a degraded priest who returns without reordination. -/
theorem the_analogy_of_reconciliation_without_repetition_yields_a_preserved_character_in_both_baptism_and_orders
    {R : Type}
    (baptism order : R)
    (repeated lost : R → Prop)
    (practice : ¬ repeated baptism ∧ ¬ repeated order)
    (restoration : ∀ r, lost r → repeated r) :
    ¬ lost baptism ∧ ¬ lost order := ⟨fun h => practice.1 (restoration _ h),fun h => practice.2 (restoration _ h)⟩

/-- III.82.8, co.. The earlier account in III.63.5 grounds the permanence of the mark. The determination attaches the consecrating capacity to the mark and concedes the disciplinary deprivation. -/
theorem the_permanence_of_priestly_character_carries_its_consecrating_power_through_degradation
    {E : Type}
    (mark : E)
    (fromPriesthood subjectPersists indelible powerRemains mayExercise : E → Prop)
    (source : fromPriesthood mark)
    (subject : subjectPersists mark)
    (permanence : ∀ x, fromPriesthood x → subjectPersists x → indelible x)
    (attached : ∀ x, indelible x → powerRemains x)
    (penalty : ¬ mayExercise mark) :
    (indelible mark ∧ powerRemains mark) ∧ ¬ mayExercise mark := by
  have kept := Aquinas.Tertia.a_permanent_priesthood_and_an_incorruptible_subject_ground_indelibility E mark fromPriesthood subjectPersists indelible source subject permanence
  exact ⟨⟨kept,attached _ kept⟩,penalty⟩

end Aquinas.ActingForTheChurchAndRetainingOrders
