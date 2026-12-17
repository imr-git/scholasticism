import Scholasticism.Aquinas.AngerAsPassionAndTheRankOfFortitudeAmongTheCardinalVirtuesDisputed
import Scholasticism.Aquinas.TertiaBaptismalReception

namespace Aquinas.TheWitnessOfTheInnocentsAndTheVirtuesOfTestimonyDisputed

/-- II-II.124.1, arg. 1. The objection cites Hilary on the children commemorated as the Holy Innocents. Receiving the glory of martyrdom in infancy challenges an inference from receiving that glory to having exercised voluntary choice. The reply will distinguish personal merit from grace. -/
theorem hilarys_attribution_of_the_martyrs_glory_to_the_innocents_challenges_a_universal_requirement_of_personal_choice
    {P : Type}
    (receivesGlory personallyChose : P → Prop)
    (infant : P)
    (hilary : receivesGlory infant)
    (withoutChoice : ¬ personallyChose infant) :
    ¬ (∀ p, receivesGlory p → personallyChose p) := fun h => withoutChoice (h infant hilary)

/-- II-II.124.1, arg. 2. The objection juxtaposes the prohibition of taking one’s own life with Augustine’s report of certain women commemorated in the church. To derive praise for the act itself from their commemoration would require a premise extending that commemoration to every reported deed. -/
theorem commemoration_of_a_person_does_not_by_itself_establish_the_moral_status_of_every_action_attributed_to_that_person
    {P A : Type}
    (honored : P → Prop)
    (attributed : P → A → Prop)
    (praised : A → Prop)
    (woman : P)
    (deed : A)
    (commemoration : honored woman)
    (report : attributed woman deed)
    (comprehensive : ∀ p a, honored p → attributed p a → praised a) :
    praised deed := comprehensive woman deed commemoration report

/-- II-II.124.1, arg. 3. The objector infers that if bearing witness is virtuous then it is praiseworthy to seek the occasion. A rule moving from the praise of a response to the praise of seeking its occasion is necessary for this inference. -/
theorem praising_a_virtue_does_not_immediately_require_willing_the_occasion_of_an_unjust_injury
    {A : Type}
    (responseIsVirtuous seekingOccasionPraiseworthy : A → Prop)
    (witness : A)
    (disapproval : ¬ seekingOccasionPraiseworthy witness)
    (transfer : ∀ a, responseIsVirtuous a → seekingOccasionPraiseworthy a) :
    ¬ responseIsVirtuous witness := fun h => disapproval (transfer witness h)

/-- II-II.124.1, s. c.. The contrary reads Matthew 5 as promising the kingdom to those persecuted for justice and treats the promise of beatitude as appropriate to virtue. The proof makes the second premise explicit alongside the identification of the witness. -/
theorem the_beatitude_of_those_persecuted_for_justice_applies_to_a_witness_under_its_stated_description
    {A : Type}
    (persecutedForJustice promisedKingdom virtuous : A → Prop)
    (witness : A)
    (caseOfWitness : persecutedForJustice witness)
    (matthew : ∀ a, persecutedForJustice a → promisedKingdom a)
    (theologicalPremise : ∀ a, promisedKingdom a → virtuous a) :
    virtuous witness := theologicalPremise witness (matthew witness caseOfWitness)

/-- II-II.124.1, ad 1. Aquinas declines a conjecture that the infants miraculously attained the use of free will for want of scriptural warrant. He instead compares sacramental grace in a baptized infant with Christ’s merit in the Innocents. Two results from the baptismal treatise supply the two sides of the analogy under the stated theological premises. -/
theorem the_baptismal_analogy_for_the_innocents_allows_grace_without_postulating_a_miraculous_personal_choice
    {P : Type}
    (baptizedChild innocent : P)
    (baptismInChurch personallyProfesses memberOfChrist ordinaryWater participatesInPassion obtainsBaptismalEffect : P → Prop)
    (baptized : baptismInChurch baptizedChild)
    (absenceOfProfession : ¬ personallyProfesses baptizedChild)
    (incorporation : ∀ p, baptismInChurch p → memberOfChrist p)
    (absenceOfRite : ¬ ordinaryWater innocent)
    (christ : participatesInPassion innocent)
    (effect : ∀ p, participatesInPassion p → obtainsBaptismalEffect p) :
    (memberOfChrist baptizedChild ∧ ¬ personallyProfesses baptizedChild) ∧ (obtainsBaptismalEffect innocent ∧ ¬ ordinaryWater innocent) := ⟨Aquinas.Tertia.membership_in_christ_can_be_attributed_to_an_infant_without_a_personal_act_of_faith P baptizedChild baptismInChurch personallyProfesses memberOfChrist baptized absenceOfProfession incorporation,Aquinas.Tertia.the_principal_cause_can_give_an_effect_without_its_ordinary_instrument P innocent ordinaryWater participatesInPassion obtainsBaptismalEffect absenceOfRite christ effect⟩

/-- II-II.124.1, ad 2. A possible evidential history need not be the actual one. -/
theorem augustines_possible_ground_for_honoring_a_memory_does_not_establish_that_the_ground_actually_obtained :
    ∃ (testimonyGiven : Bool → Prop) (actual : Bool),
      (∃ possible, testimonyGiven possible) ∧ ¬ testimonyGiven actual :=
  ⟨fun history => history = true, false, ⟨true, rfl⟩, by decide⟩

/-- II-II.124.1, ad 3. Aquinas distinguishes readiness to respond rightly to an imposed wrong from giving someone an occasion to do wrong. The earlier account of a standing disposition and its outward circumstances supplies a counterexample to a requirement that a person bring about every occasion. -/
theorem readiness_to_endure_injustice_and_seeking_its_occurrence_are_distinct
    {P A : Type}
    (readyToEndure : P → Prop)
    (seeksOccasion : P → A → Prop)
    (person : P)
    (occasion : A)
    (readiness : readyToEndure person)
    (doesNotSeek : ¬ seeksOccasion person occasion) :
    ¬ (∀ p, readyToEndure p → ∀ a, seeksOccasion p a) := Aquinas.PeaceOfficeAndIntentionDisputed.a_standing_disposition_of_nonretaliation_and_an_outward_case_are_distinct_objects_of_a_precept readyToEndure seeksOccasion person occasion readiness doesNotSeek

/-- II-II.124.2, arg. 1. The objector takes the Greek name for witness, Acts 1 and Maximus’s attribution to faith as grounds for identifying the act with faith. The inference from the end witnessed to the eliciting habit requires treating the two relations as identical. -/
theorem the_etymology_of_martyr_as_witness_tells_what_is_professed_without_determining_which_habit_elicits_the_act
    {A V : Type}
    (witnesses elicitedBy : A → V → Prop)
    (act : A)
    (faith : V)
    (testimony : witnesses act faith)
    (identification : ∀ a v, witnesses a v → elicitedBy a v) :
    elicitedBy act faith := identification act faith testimony

/-- II-II.124.2, arg. 2. The objection joins Maximus, John 15 and 1 Corinthians 13. Paul’s no-profit-without-charity premise establishes a necessary condition of spiritual profit in the example. Determining which habit elicits the exterior act is a separate inference. -/
theorem the_counterfactual_in_first_corinthians_makes_charity_necessary_for_the_spiritual_profit_of_the_witness
    {A : Type}
    (hasCharity spirituallyProfits : A → Prop)
    (deed : A)
    (paul : ∀ a, ¬ hasCharity a → ¬ spirituallyProfits a)
    (absence : ¬ hasCharity deed) :
    ¬ spirituallyProfits deed := paul deed absence

/-- II-II.124.2, arg. 3. The objector cites Augustine on Cyprian. Patience is praised, but inferring that the act is elicited principally by patience assumes that every virtue praised in an act is its eliciting habit. -/
theorem praise_of_the_martyrs_patience_settles_the_eliciting_virtue_only_under_an_exclusivity_condition
    {A V : Type}
    (praisedIn elicitedBy : A → V → Prop)
    (witness : A)
    (patience : V)
    (augustine : praisedIn witness patience)
    (exclusivity : ∀ a v, praisedIn a v → elicitedBy a v) :
    elicitedBy witness patience := exclusivity witness patience augustine

/-- II-II.124.2, s. c.. The contrary reads Cyprian’s praise as identifying the courage of the witnesses. The answer gives the proper matter of courage by the good of faith or justice preserved under an externally imposed danger. -/
theorem cyprians_praise_of_fortitude_corresponds_to_remaining_faithful_under_mortal_persecution
    {A : Type}
    (keepsFaithOrJustice enduresDanger fortitudeAct : A → Prop)
    (witness : A)
    (steadfast : keepsFaithOrJustice witness)
    (suffering : enduresDanger witness)
    (virtue : ∀ a, keepsFaithOrJustice a → enduresDanger a → fortitudeAct a) :
    fortitudeAct witness := Aquinas.MartyrdomAndWitness.remaining_faithful_under_mortal_persecution_fits_the_proper_matter_of_fortitude keepsFaithOrJustice enduresDanger fortitudeAct witness steadfast suffering virtue

/-- II-II.124.2, ad 1. The reply reads Romans 3 on the justice of faith. It distinguishes the good in which the person stands firm from the virtue by which the person stands firm. An act may accordingly have both descriptions without identifying the virtues. -/
theorem faith_as_the_good_maintained_and_fortitude_as_the_eliciting_habit_can_belong_to_one_act
    {A V : Type}
    (maintains elicitedBy : A → V → Prop)
    (act : A)
    (faith fortitude : V)
    (endOfAct : maintains act faith)
    (source : elicitedBy act fortitude)
    (distinct : faith ≠ fortitude) :
    ∃ v w, maintains act v ∧ elicitedBy act w ∧ v ≠ w := ⟨faith,fortitude,endOfAct,source,distinct⟩

/-- II-II.124.2, ad 2. The reply distinguishes the commanding virtue of charity from the eliciting virtue of fortitude. The general argument on merit applies when charity directs a virtuous act to the final end, under the theological premise concerning grace. -/
theorem an_act_elicited_by_fortitude_can_receive_its_meritorious_order_from_charity
    {A : Type}
    (elicitedByFortitude commandedByCharity directedToGlory meritorious : A → Prop)
    (witness : A)
    (fortitude : elicitedByFortitude witness)
    (love : commandedByCharity witness)
    (order : ∀ a, commandedByCharity a → directedToGlory a)
    (grace : ∀ a, commandedByCharity a → directedToGlory a → meritorious a) :
    elicitedByFortitude witness ∧ meritorious witness := ⟨fortitude,Aquinas.MoralMerit.charity_orders_acts_of_other_virtues_to_the_merited_end commandedByCharity directedToGlory meritorious witness love order grace⟩

/-- II-II.124.2, ad 3. Aquinas recalls that steadfast endurance is the principal act of fortitude. Patience serves the same act and can therefore receive praise without displacing fortitude as the virtue eliciting the act. -/
theorem patience_accompanies_martyrdom_by_assisting_the_principal_act_of_endurance
    {A : Type}
    (endurance properToFortitude manifestsPatience : A → Prop)
    (witness : A)
    (steadfast : endurance witness)
    (principal : ∀ a, endurance a → properToFortitude a)
    (patience : ∀ a, endurance a → manifestsPatience a) :
    properToFortitude witness ∧ manifestsPatience witness := ⟨principal witness steadfast,patience witness steadfast⟩

end Aquinas.TheWitnessOfTheInnocentsAndTheVirtuesOfTestimonyDisputed
