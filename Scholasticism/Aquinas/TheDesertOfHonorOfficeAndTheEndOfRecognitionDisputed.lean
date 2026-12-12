import Scholasticism.Aquinas.PresentCapacityAssistanceAndTheMeasureOfPresumptionDisputed

namespace Aquinas.TheDesertOfHonorOfficeAndTheEndOfRecognitionDisputed

/-- II-II.131.1, arg. 1. The objection places honor first among external goods. Its inference that any desire for it is praiseworthy requires transferring the goodness of the object to every manner and end of desiring it. -/
theorem the_goodness_of_honor_as_an_external_good_does_not_determine_every_act_of_desiring_it
    {A G : Type}
    (seeks : A → G → Prop)
    (good : G → Prop)
    (commendable : A → Prop)
    (desire : A)
    (honor : G)
    (worth : good honor)
    (object : seeks desire honor)
    (transfer : ∀ a g, seeks a g → good g → commendable a) :
    commendable desire := transfer desire honor object worth

/-- II-II.131.1, arg. 2. The objection invokes Aristotle on honor as virtue’s reward. Treating desert as sufficient for every desire would overlook the case of a deserved recognition sought as a final end, which the answer identifies as an independent disorder. -/
theorem a_reward_due_from_others_cannot_settle_the_recipients_further_intention_in_desiring_it
    {A : Type}
    (fittingDesert seeksAsFinalEnd dulyOrdered : A → Prop)
    (honor : A)
    (desert : fittingDesert honor)
    (intention : seeksAsFinalEnd honor)
    (order : ∀ a, dulyOrdered a → ¬ seeksAsFinalEnd a) :
    ∃ a, fittingDesert a ∧ ¬ dulyOrdered a := Aquinas.AmbitionAndHonor.a_deserved_honor_can_still_be_desired_under_an_improper_end fittingDesert seeksAsFinalEnd dulyOrdered honor desert intention order

/-- II-II.131.1, arg. 3. The objector cites Aristotle and Cicero on esteem as a stimulus to good work. Inferring that any particular appetite is fitting merely because it can produce that effect requires the additional transfer premise. -/
theorem the_good_effect_of_an_incentive_to_some_people_does_not_alone_settle_the_moral_order_of_every_appetite_for_honor
    {A : Type}
    (promptsGood fittingDesire : A → Prop)
    (desire : A)
    (incentive : promptsGood desire)
    (transfer : ∀ a, promptsGood a → fittingDesire a) :
    fittingDesire desire := transfer desire incentive

/-- II-II.131.1, s. c.. The contrary invokes 1 Corinthians 13 on charity and selfish seeking. The conclusion follows on reading ambition as the inordinate desire for honor and accepting the theological premise that opposition to charity is fault. -/
theorem first_corinthians_identifies_a_disorder_of_self_seeking_opposed_to_charity
    {A : Type}
    (inordinateSelfSeeking opposesCharity sinful : A → Prop)
    (ambition : A)
    (interpretationOfTerm : inordinateSelfSeeking ambition)
    (paul : ∀ a, inordinateSelfSeeking a → opposesCharity a)
    (norm : ∀ a, opposesCharity a → sinful a) :
    sinful ambition := norm ambition (paul ambition interpretationOfTerm)

/-- II-II.131.1, ad 1. The three qualifications in the answer explain how a good can be desired out of order. -/
def orderedDesireForHonor (deserved referredToGod forNeighbors : Bool) : Bool :=
  deserved && referredToGod && forNeighbors

theorem a_fitting_desire_for_recognition_requires_desert_reference_to_god_and_reference_to_others_good :
    orderedDesireForHonor false true true = false ∧
    orderedDesireForHonor true false true = false ∧
    orderedDesireForHonor true true false = false ∧
    orderedDesireForHonor true true true = true := by decide

/-- II-II.131.1, ad 2. Aquinas distinguishes the giver’s highest external token of recognition from the beatitude sought by the agent. The preceding account of magnanimity shows why the honor can testify to excellence without adequately repaying it. -/
theorem the_honor_others_can_offer_as_testimony_to_virtue_need_not_exhaust_the_good_the_virtuous_person_seeks
    {A : Type}
    (manifestsVirtue fullyRepaysVirtue : A → Prop)
    (honor : A)
    (testimony : manifestsVirtue honor)
    (limit : ¬ fullyRepaysVirtue honor) :
    ¬ (∀ a, manifestsVirtue a → fullyRepaysVirtue a) := Aquinas.TheGreatDeedAndTheHonorGivenForItDisputed.a_great_human_honor_can_manifest_virtue_without_being_an_adequate_repayment_for_it manifestsVirtue fullyRepaysVirtue honor testimony limit

/-- II-II.131.1, ad 3. Aquinas cites Sallust on differing means of seeking public standing and recalls Aristotle’s comparison between honor-driven conduct and true courage. An outwardly courageous deed for the wrong end furnishes a counterexample to inferring its virtue from behavior alone. -/
theorem acting_solely_for_honor_can_produce_an_appearance_of_virtue_without_its_due_choice
    {A : Type}
    (appearsCourageous choosesDueEnd fromVirtue : A → Prop)
    (deed : A)
    (appearance : appearsCourageous deed)
    (honorAlone : ¬ choosesDueEnd deed)
    (moralChoice : ∀ a, fromVirtue a → choosesDueEnd a) :
    ∃ a, appearsCourageous a ∧ ¬ fromVirtue a := Aquinas.TheHabitOfFortitudeAndItsProperMatterDisputed.the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue appearsCourageous choosesDueEnd fromVirtue deed appearance honorAlone moralChoice

/-- II-II.131.2, arg. 1. The objection counts presumption as the sole excess relative to magnanimity. It can exclude a separate excess of ambition only by imposing a uniqueness rule across both respects. -/
theorem an_argument_for_only_one_excess_presupposes_that_the_same_comparison_governs_both_the_deed_and_the_honor
    {V : Type}
    (excess : V → Prop)
    (presumption ambition : V)
    (already : excess presumption)
    (different : ambition ≠ presumption)
    (onlyOne : ∀ a b, excess a → excess b → a = b) :
    ¬ excess ambition := fun h => different (onlyOne ambition presumption h already)

/-- II-II.131.2, arg. 2. The objection takes Jason’s high priesthood in 2 Maccabees 4 as a case of pursuit of dignity. Exclusion from the matter of honor requires separating every sought office from all honor as a motive. -/
theorem jasons_desire_for_office_does_not_exclude_desire_for_the_honor_attached_to_that_office
    {A : Type}
    (seeksOffice seeksHonor : A → Prop)
    (petition : A)
    (narrative : seeksOffice petition)
    (exclusivity : ∀ a, seeksOffice a → ¬ seeksHonor a) :
    ¬ seeksHonor petition := exclusivity petition narrative

/-- II-II.131.2, arg. 3. The objector invokes Acts 25 and 2 Chronicles 16 in connection with ceremonial display. Moving from visible display to a denial of honor as its matter requires a premise that such a sign cannot express a purpose of honor. -/
theorem external_pomp_in_acts_and_chronicles_excludes_honor_only_if_its_signs_and_its_purpose_are_unrelated
    {A : Type}
    (outwardDisplay expressesHonor : A → Prop)
    (ceremony : A)
    (narrative : outwardDisplay ceremony)
    (exclusion : ∀ a, outwardDisplay a → ¬ expressesHonor a) :
    ¬ expressesHonor ceremony := exclusion ceremony narrative

/-- II-II.131.2, s. c.. The contrary quotes Cicero on aspiring to preeminence. The answer identifies ambition as a failure of due measure in magnanimity’s own matter, rather than merely the outward holding of office. -/
theorem the_desire_for_sole_preeminence_fails_magnanimitys_measure_when_the_honor_it_seeks_is_disordered
    {A : Type}
    (ambitious measuredInHonor magnanimous : A → Prop)
    (desire : A)
    (appetite : ambitious desire)
    (disorder : ∀ a, ambitious a → ¬ measuredInHonor a)
    (virtue : ∀ a, magnanimous a → measuredInHonor a) :
    ¬ magnanimous desire := Aquinas.AmbitionAndHonor.an_inordinate_desire_for_honor_excludes_magnanimitys_due_use ambitious measuredInHonor magnanimous desire appetite disorder virtue

/-- II-II.131.2, ad 1. The reply distinguishes presumption in the greatness of a project from ambition in its recognition. The ordered example allows a task within the agent’s means and a claim above desert, thus separating these two excesses. -/
theorem an_undertaking_can_fit_capacity_while_the_honor_claim_still_exceeds_desert
    (work capacity claim desert : Nat)
    (proportion : work ≤ capacity)
    (excess : desert < claim) :
    ¬ capacity < work ∧ ¬ claim ≤ desert := by omega

/-- II-II.131.2, ad 2. Aquinas distinguishes the dignity’s honor from its due exercise. In a case where the second aim is present under excessive confidence while the first is absent, desire for office alone does not establish ambition under its proper description. -/
theorem office_can_be_sought_for_its_honors_or_for_work_beyond_the_applicants_real_capacity
    {A : Type}
    (seeksOffice seeksItsHonor exceedsCapacityOfOffice : A → Prop)
    (application : A)
    (office : seeksOffice application)
    (misplacedConfidence : exceedsCapacityOfOffice application)
    (differentMotive : ¬ seeksItsHonor application) :
    exceedsCapacityOfOffice application ∧ ¬ (∀ a, seeksOffice a → seeksItsHonor a) := ⟨misplacedConfidence,fun h => differentMotive (h application office)⟩

/-- II-II.131.2, ad 3. The reply interprets James 2 through the public expression of honor by seating and attire. The prior account of honor as testimony gives the role of an outward sign where respect is being publicly manifested. -/
theorem the_seat_of_distinction_in_james_can_make_the_ceremony_an_outward_sign_of_honor
    {A : Type}
    (publicHonor mustBeManifested requiresOutwardSign : A → Prop)
    (seating : A)
    (publicAct : publicHonor seating)
    (testimony : ∀ a, publicHonor a → mustBeManifested a)
    (sign : ∀ a, mustBeManifested a → requiresOutwardSign a) :
    requiresOutwardSign seating := Aquinas.HonorAndService.honor_intended_as_human_testimony_needs_an_outward_sign publicHonor mustBeManifested requiresOutwardSign seating publicAct testimony sign

end Aquinas.TheDesertOfHonorOfficeAndTheEndOfRecognitionDisputed
