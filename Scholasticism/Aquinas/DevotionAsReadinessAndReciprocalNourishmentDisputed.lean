import Scholasticism.Aquinas.BodilySignsAndDedicationToDivineServiceDisputed
import Scholasticism.Aquinas.MoralSinSubject
import Scholasticism.Aquinas.ReligionAndDevotion

namespace Aquinas.DevotionAsReadinessAndReciprocalNourishmentDisputed

/-- II-II.82.1, arg. 1. The objection reads 2 Chronicles 29 as qualifying sacrifices and praises by the manner in which they are offered. Its exclusion of a distinct act requires that devotion be merely a manner. -/
theorem the_chronicles_objection_treats_the_devout_mode_of_an_offering_as_exhausting_what_devotion_is
    {D : Type}
    (merelyAMode distinctAct : D → Prop)
    (devotion : D)
    (exhaustiveReading : merelyAMode devotion)
    (exclusion : ∀ d, merelyAMode d → ¬ distinctAct d) :
    ¬ distinctAct devotion := exclusion devotion exhaustiveReading

/-- II-II.82.1, arg. 2. The objection offers mental meditation and bodily kneeling as two things done devoutly. Their difference shows that acts described as devout need not share an immediate kind. -/
theorem devout_meditation_and_kneeling_have_different_immediate_kinds
    {A K : Type}
    (devoutly : A → Prop)
    (immediateKind : A → K)
    (meditation kneeling : A)
    (mental : devoutly meditation)
    (bodily : devoutly kneeling)
    (differentKinds : immediateKind meditation ≠ immediateKind kneeling) :
    ¬ (∀ a b, devoutly a → devoutly b → immediateKind a = immediateKind b) := fun h => differentKinds (h meditation kneeling mental bodily)

/-- II-II.82.1, arg. 3. The objection divides special acts between cognitive and appetitive powers. Eliminating both kinds would indeed exclude a special act. -/
theorem the_objection_by_division_must_exclude_devotion_from_both_cognition_and_appetite
    {A : Type}
    (specialAct cognitive appetitive : A → Prop)
    (devotion : A)
    (division : ∀ a, specialAct a → cognitive a ∨ appetitive a)
    (notCognitive : ¬ cognitive devotion)
    (notAppetitive : ¬ appetitive devotion) :
    ¬ specialAct devotion := fun h => (division devotion h).elim notCognitive notAppetitive

/-- II-II.82.1, s. c.. The contrary attributes a distinct ground of merit to devotion and invokes the antecedent account of merit through acts. -/
theorem the_contrary_reasons_from_a_special_ground_of_merit_to_a_corresponding_act
    {D A : Type}
    (properMerit : D → Prop)
    (grounds : A → D → Prop)
    (devotion : D)
    (merit : properMerit devotion)
    (requiresAct : ∀ d, properMerit d → ∃ a, grounds a d) :
    ∃ a, grounds a devotion := requiresAct devotion merit

/-- II-II.82.1, ad 1. The reply appeals to the will moving other powers. The earlier command theorem yields a subordinate power sharing the voluntary character relevant to doing its work devoutly. -/
theorem a_power_distinct_from_will_can_participate_in_the_mode_imparted_by_the_wills_command
    {P : Type}
    (commanded sharesVoluntaryMode : P → Prop)
    (faculty will : P)
    (distinct : faculty ≠ will)
    (control : commanded faculty)
    (participation : ∀ p, commanded p → sharesVoluntaryMode p) :
    ∃ p, p ≠ will ∧ sharesVoluntaryMode p := Aquinas.MoralSinSubject.command_extends_voluntariness_to_other_powers commanded sharesVoluntaryMode faculty will distinct control participation

/-- II-II.82.1, ad 2. Aquinas distinguishes the movement of the mover from the movements of those moved. One originating act can move both an inward act and a bodily act. -/
theorem one_movement_of_will_can_account_for_devout_acts_of_two_different_kinds
    {A K : Type}
    (moves : A → A → Prop)
    (kindOf : A → K)
    (readiness meditation kneeling : A)
    (mental : moves readiness meditation)
    (bodily : moves readiness kneeling)
    (kinds : kindOf meditation ≠ kindOf kneeling) :
    ∃ a b, moves readiness a ∧ moves readiness b ∧ kindOf a ≠ kindOf b := ⟨meditation, kneeling, mental, bodily, kinds⟩

/-- II-II.82.1, ad 3. The reply places devotion in the appetite as a movement of will. The earlier readiness result locates the act before execution. -/
theorem a_ready_will_to_serve_already_supplies_the_appetitive_act_sought_in_the_division
    {A : Type}
    (readyForService actOfWill alreadyExecuted : A → Prop)
    (offering : A)
    (devotion : readyForService offering)
    (volition : ∀ a, readyForService a → actOfWill a)
    (readinessOnly : ¬ alreadyExecuted offering) :
    actOfWill offering ∧ ¬ alreadyExecuted offering := Aquinas.ReligionAndDevotion.readiness_to_serve_is_an_act_of_will_before_external_performance readyForService actOfWill alreadyExecuted offering devotion volition readinessOnly

/-- II-II.82.2, arg. 1. The objection argues from Dionysius on lovers belonging to the beloved. If every self-giving to God is assigned immediately to charity, devotion falls under that assignment. -/
theorem dionysiuss_account_of_love_explains_self_giving_but_does_not_yet_specify_the_service_offered
    {A : Type}
    (givesSelfToGod immediatelyOfCharity : A → Prop)
    (devotion : A)
    (surrender : givesSelfToGod devotion)
    (exclusiveReading : ∀ a, givesSelfToGod a → immediatelyOfCharity a) :
    immediatelyOfCharity devotion := exclusiveReading devotion surrender

/-- II-II.82.2, arg. 2. The objection compares devotion with fuel and charity with fire. A contrary priority under the very same asymmetric relation cannot also hold. -/
theorem the_fire_and_fuel_objection_needs_both_claims_of_priority_to_use_one_strict_order
    {D : Type}
    (precedes : D → D → Prop)
    (devotion charity : D)
    (fuel : precedes devotion charity)
    (asymmetry : ∀ d e, precedes d e → ¬ precedes e d) :
    ¬ precedes charity devotion := asymmetry devotion charity fuel

/-- II-II.82.2, arg. 3. The objector cites Leo’s interpretation of the declaration about Caesar. The political usage shows that the term can be applied to a human ruler. -/
theorem the_civic_use_of_the_word_devotion_has_a_temporal_recipient
    {P : Type}
    (calledDevotionToward : P → Prop)
    (ruler god : P)
    (civicUsage : calledDevotionToward ruler)
    (distinction : ruler ≠ god) :
    ∃ p, calledDevotionToward p ∧ p ≠ god := ⟨ruler, civicUsage, distinction⟩

/-- II-II.82.2, s. c.. The contrary appeals to devotio from devovendo and to the vow as an act of religion. The inference takes their relation of dedication as one relevant to the virtue. -/
theorem the_contrary_connects_devotion_with_a_vow_by_reference_to_the_dedication_of_oneself
    {A V : Type}
    (belongsTo : A → V)
    (devotion vow : A)
    (religion : V)
    (vowClass : belongsTo vow = religion)
    (dedication : belongsTo devotion = belongsTo vow) :
    belongsTo devotion = religion := dedication.trans vowClass

/-- II-II.82.2, ad 1. Aquinas assigns adherence to God through union to charity, and the readiness for service to religion immediately. Charity can in turn be the principle from which the readiness arises. -/
theorem dedication_to_a_work_of_worship_and_spiritual_union_specify_different_immediate_relations
    {V A : Type}
    (immediatelyElicits isPrincipleOf : V → A → Prop)
    (charity religion : V)
    (unionWithGod readinessForWorship : A)
    (love : immediatelyElicits charity unionWithGod)
    (service : immediatelyElicits religion readinessForWorship)
    (root : isPrincipleOf charity readinessForWorship) :
    (∃ a, immediatelyElicits charity a) ∧ (∃ a, immediatelyElicits religion a ∧ isPrincipleOf charity a) := ⟨⟨unionWithGod, love⟩, ⟨readinessForWorship, service, root⟩⟩

/-- II-II.82.2, ad 2. Distinct stages distinguish the two directions of dependence. -/
theorem initial_love_can_precede_service_and_its_exercise_can_precede_the_growth_of_love :
    ∃ initialLove exerciseOfService strengthenedLove : Nat,
      initialLove < exerciseOfService ∧ exerciseOfService < strengthenedLove ∧
      ¬ (strengthenedLove < initialLove) :=
  ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- II-II.82.2, ad 3. Aquinas takes reverence toward a saint as minister to pass to God. Temporal allegiance terminates in a different service. -/
theorem devotion_to_a_saint_as_minister_and_allegiance_to_a_ruler_have_distinct_termini
    {A P : Type}
    (finalRecipient : A → P)
    (reverenceToSaint civilAllegiance : A)
    (god ruler : P)
    (minister : finalRecipient reverenceToSaint = god)
    (civic : finalRecipient civilAllegiance = ruler)
    (distinctEnds : god ≠ ruler) :
    finalRecipient reverenceToSaint ≠ finalRecipient civilAllegiance := fun h => distinctEnds (minister.symm.trans (h.trans civic))

end Aquinas.DevotionAsReadinessAndReciprocalNourishmentDisputed
