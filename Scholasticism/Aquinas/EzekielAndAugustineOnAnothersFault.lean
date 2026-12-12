import Scholasticism.Aquinas.TheChildOfClassicianusAndTheGiftToCommonNature
import Scholasticism.Aquinas.JobAndTheManBornBlind

namespace Aquinas.EzekielAndAugustineOnAnothersFault

/-- I-II.87.8, arg. 1. Exodus speaks of visiting the fathers’ offenses on descendants and Matthew 23 addresses a later generation. A spiritual verdict requires an additional reading of the kind of consequence meant. -/
theorem the_family_language_of_exodus_and_matthew_places_later_people_under_a_warning_but_does_not_by_itself_classify_the_consequence_as_spiritual
    {P : Type}
    (child : P)
    (warned visited spiritual : P → Prop)
    (address : warned child)
    (reading : ∀ p, warned p → visited p)
    (kind : ∀ p, visited p → spiritual p) :
    visited child ∧ spiritual child := by
  have v := reading _ address
  exact ⟨v,kind _ v⟩

/-- I-II.87.8, ad 1. The reply reads bodily consequences and spiritual participation separately. Exodus qualifies the addressees by their hatred. Matthew 23:32 speaks of filling the fathers’ measure. -/
theorem the_qualification_in_exodus_and_the_imitation_in_matthew_allow_a_warning_to_descendants_without_imputing_a_fathers_personal_deed_to_every_child
    {P : Type}
    (child : P)
    (descends hates visited personallyLiable sharesOffense bodilyLoss spiritualSentence imitates : P → Prop)
    (birth : descends child)
    (refusal : ¬ hates child)
    (qualification : ∀ p, visited p → hates p)
    (culpability : ∀ p, hates p → personallyLiable p)
    (innocent : ¬ sharesOffense child)
    (temporal : bodilyLoss child)
    (sentence : ∀ p, spiritualSentence p → sharesOffense p)
    (model : ∀ p, imitates p → sharesOffense p) :
    (bodilyLoss child ∧ ¬ spiritualSentence child ∧ ¬ imitates child) ∧ ¬ (∀ p, descends p → visited p) := by
  have h := Aquinas.TheChildOfClassicianusAndTheGiftToCommonNature.the_visitations_in_exodus_do_not_charge_an_unparticipating_child_with_a_parents_later_personal_offense child descends hates visited personallyLiable sharesOffense bodilyLoss spiritualSentence birth refusal qualification culpability innocent temporal sentence
  exact ⟨⟨h.2.1.1,h.2.1.2,fun i => innocent (model _ i)⟩,h.2.2⟩

/-- I-II.87.8, arg. 2. The objection cites a historical rule about treason. Its analogical transfer can at most yield a sanction of the kind assumed in the comparison. -/
theorem transferring_the_example_from_human_law_to_divine_justice_presupposes_agreement_about_the_kind_of_penalty
    {P K : Type}
    (child : P)
    (temporal : K)
    (humanRule divineRule : P → K → Prop)
    (exampleOfLaw : humanRule child temporal)
    (transfer : ∀ p k, humanRule p k → divineRule p k) :
    divineRule child temporal := transfer _ _ exampleOfLaw

/-- I-II.87.8, ad 2. The reply limits the historical legal example to bodily or temporal loss and says deterrence may concern others. The proof separates that limited purpose from personal blame. -/
theorem an_outward_consequence_intended_to_deter_later_wrongdoing_does_not_itself_establish_that_its_bearer_is_spiritually_culpable
    {P : Type}
    (person observer : P)
    (outward spirituallyGuilty : P → Prop)
    (intendedToDeter : P → P → Prop)
    (loss : outward person)
    (aim : intendedToDeter person observer)
    (innocence : ¬ spirituallyGuilty person) :
    (outward person ∧ intendedToDeter person observer) ∧ ¬ (∀ p, outward p → spirituallyGuilty p) := ⟨⟨loss,aim⟩,fun all => innocence (all _ loss)⟩

/-- I-II.87.8, arg. 3. The objector asks why Scripture singles out descendants if a stranger who imitates the same conduct also incurs a personal liability. -/
theorem holding_imitators_responsible_applies_the_same_principle_to_a_stranger_and_a_descendant_who_make_the_same_choice
    {P : Type}
    (relative stranger : P)
    (imitates liable : P → Prop)
    (imitators : imitates relative ∧ imitates stranger)
    (personal : ∀ p, imitates p → liable p) :
    liable relative ∧ liable stranger := ⟨personal _ imitators.1,personal _ imitators.2⟩

/-- I-II.87.8, ad 3. Aquinas mentions recurring household examples, observation of consequences, and the indirect effect upon a relative. These facts concern attention and susceptibility. The transition to personal culpability still requires the person’s own choice. -/
theorem household_example_can_explain_a_different_exposure_to_a_warning_without_making_descent_sufficient_for_personal_guilt
    {P : Type}
    (child outsider : P)
    (household observes imitates culpable : P → Prop)
    (relation : household child ∧ ¬ household outsider)
    (experience : ∀ p, household p → observes p)
    (noImitation : ¬ imitates child)
    (participation : ∀ p, culpable p → imitates p) :
    (observes child ∧ ¬ culpable child) ∧ ¬ (∀ p, household p → culpable p) := by
  have n := fun (c : culpable child) => noImitation (participation _ c)
  exact ⟨⟨experience _ relation.1,n⟩,fun all => n (all _ relation.1)⟩

/-- I-II.87.8, s. c.. Ezekiel 18:14, 17 and 20 make the counterexample explicit. The son sees his father’s acts and refrains from them. The two individual souls belong to God. -/
theorem ezekiels_righteous_son_can_see_and_refuse_his_fathers_deeds_and_thereby_exemplify_the_prophets_rule_of_personal_accountability
    {P : Type}
    (son father : P)
    (sees refuses bearsParentalFault : P → Prop)
    (doesWrong : P → Prop)
    (caseOfSon : sees son ∧ refuses son)
    (caseOfFather : doesWrong father)
    (faithful : ∀ p, refuses p → ¬ doesWrong p)
    (accountable : ∀ p, bearsParentalFault p → doesWrong p) :
    (sees son ∧ ¬ bearsParentalFault son) ∧ son ≠ father := by
  have n := faithful _ caseOfSon.2
  exact ⟨⟨caseOfSon.1,fun b => n (accountable _ b)⟩,fun eq => n (eq.symm ▸ caseOfFather)⟩

/-- I-II.87.8, co.. Augustine asks whether the household of Classicianus can be spiritually sanctioned for his act. Aquinas distinguishes satisfaction freely undertaken, bodily consequences and a spiritual deprivation involving the person’s own fault. -/
theorem bearing_anothers_satisfaction_or_temporal_burden_can_coexist_with_freedom_from_spiritual_penalty_for_that_persons_private_fault
    {P : Type}
    (innocent : P)
    (personallyGuilty spiritualPenalty bearsSatisfaction temporal : P → Prop)
    (acceptance : bearsSatisfaction innocent)
    (own : ¬ personallyGuilty innocent)
    (responsibility : ∀ p, spiritualPenalty p → personallyGuilty p)
    (outward : temporal innocent) :
    (bearsSatisfaction innocent ∧ temporal innocent ∧ ¬ spiritualPenalty innocent) ∧ ¬ (∀ p, temporal p → spiritualPenalty p) := by
  have h := Aquinas.MoralPenalDebt.spiritual_loss_as_punishment_requires_personal_fault personallyGuilty spiritualPenalty bearsSatisfaction innocent acceptance own responsibility
  exact ⟨⟨h.1,outward,h.2⟩,fun all => h.2 (all _ outward)⟩

end Aquinas.EzekielAndAugustineOnAnothersFault
