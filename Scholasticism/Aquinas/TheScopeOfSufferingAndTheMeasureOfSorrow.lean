import Scholasticism.Aquinas.MoralVirtueMean
import Scholasticism.Aquinas.TheGoodsOfThePassionAndTheSenseOfFigures

namespace Aquinas.TheScopeOfSufferingAndTheMeasureOfSorrow

/-- III.46.5, arg. 1. Hilary On the Trinity X.11 speaks of the completion of human suffering. The objector takes its range to include every kind individually. If so, any particular instance falls under it. The reply changes the range of quantification. -/
theorem hilarys_language_of_completeness_requires_a_choice_of_what_is_being_counted
    {K : Type}
    (particular : K)
    (human endured : K → Prop)
    (kind : human particular)
    (unqualified : ∀ k, human k → endured k) :
    endured particular := unqualified _ kind

/-- III.46.5, ad 1. Applying the article’s scope theorem to Hilary’s genera and species supplies a witness in any specified genus, while the Johannine exception excludes a universal assertion over species. -/
theorem every_genus_represented_and_one_species_omitted_make_the_two_readings_of_hilary_distinct
    {K G : Type}
    (genus : K → G)
    (endured : K → Prop)
    (exceptionKind : K)
    (chosenGenus : G)
    (coverage : ∀ g, (∃ k, genus k = g ∧ endured k))
    (john : ¬ endured exceptionKind) :
    (∃ k, genus k = chosenGenus ∧ endured k) ∧ ¬ (∀ k, endured k) := by
  have scope := Aquinas.Tertia.suffering_in_each_class_does_not_entail_suffering_every_individual_kind K G genus endured exceptionKind coverage john
  exact ⟨scope.1 chosenGenus,scope.2⟩

/-- III.46.5, arg. 2. Isaiah 52 places exaltation beside disfigurement. The objection transfers the completeness of gifts to the range of afflictions. A rule assigning each sort of affliction on the basis of full endowment is needed for the inference. -/
theorem the_parallel_from_exaltation_to_disfigurement_would_transfer_completeness_only_under_an_added_rule
    {P K : Type}
    (christ : P)
    (fullGifts : P → Prop)
    (affliction : K → Prop)
    (endured : P → K → Prop)
    (fullness : fullGifts christ)
    (transfer : ∀ p k, fullGifts p → affliction k → endured p k) :
    ∀ k, affliction k → endured christ k := fun k h => transfer _ k fullness h

/-- III.46.5, ad 2. Aquinas construes Isaiah’s analogy in terms of the magnitude of elevation and humiliation. Ranks can agree while counts differ. A witness with these properties defeats the rule that like ranks always require like counts. -/
theorem extremes_of_rank_leave_open_different_counts_of_gifts_and_afflictions
    {T : Type}
    (gifts sufferings : T)
    (rank count : T → Nat)
    (analogy : rank gifts = rank sufferings)
    (variation : count gifts ≠ count sufferings) :
    (rank gifts = rank sufferings ∧ count gifts ≠ count sufferings) ∧ ¬ (∀ x y, rank x = rank y → count x = count y) := ⟨⟨analogy,variation⟩,fun all => variation (all _ _ analogy)⟩

/-- III.46.5, arg. 3. The objection moves from deliverance from every class of sin to the endurance of every class of suffering. Making each sufferable class correspond to some sin whose redemption requires it displays the hidden premise. -/
theorem extending_the_reach_of_redemption_to_the_range_of_sufferings_requires_a_matching_premise
    {S G : Type}
    (redeemed : S → Prop)
    (endured : G → Prop)
    (requires : S → G → Prop)
    (universal : ∀ s, redeemed s)
    (matching : ∀ g, (∃ s, requires s g))
    (necessity : ∀ s g, requires s g → redeemed s → endured g) :
    ∀ g, endured g := by
  intro g
  obtain ⟨s,h⟩ := matching g
  exact necessity s g h (universal s)

/-- III.46.5, ad 3. Aquinas says the least suffering would have sufficed to redeem from all sins, while a breadth of classes was fitting. If the same suffering suffices in two different cases, adequacy alone cannot require a different suffering for each case. -/
theorem a_single_sufficient_passion_precludes_the_need_for_distinct_sufferings_for_distinct_sins
    {M S : Type}
    (one : M)
    (first second : S)
    (sufficesFor : M → S → Prop)
    (distinct : first ≠ second)
    (sufficient : ∀ s, sufficesFor one s) :
    (sufficesFor one first ∧ sufficesFor one second) ∧ ¬ (∀ m a b, sufficesFor m a → sufficesFor m b → a = b) := ⟨⟨sufficient _,sufficient _⟩,fun separate => distinct (separate _ _ _ (sufficient _) (sufficient _))⟩

/-- III.46.5, s. c.. John 19:32–33 differentiates what happened to a companion from what happened to Jesus. A kind attested in the former case and absent in the latter refutes an unqualified statement across individual sufferings. -/
theorem john_gives_a_particular_counterexample_to_distribution_over_every_individual_suffering
    {P K : Type}
    (christ companion : P)
    (instanceKind : K)
    (underwent : P → K → Prop)
    (john : underwent companion instanceKind ∧ ¬ underwent christ instanceKind) :
    (∃ k, underwent companion k ∧ ¬ underwent christ k) ∧ ¬ (∀ k, underwent christ k) := ⟨⟨instanceKind,john⟩,fun all => john.2 (all _)⟩

/-- III.46.5, co.. Some distinct species of suffering that could terminate one life are mutually exclusive. Even without identifying which one was absent, that incompatibility excludes every species being endured. Aquinas separately organizes the genera according to source, good affected, and embodied capacity affected. -/
theorem two_mutually_exclusive_species_prevent_a_universal_distribution_across_all_species
    {K : Type}
    (first second : K)
    (endured : K → Prop)
    (contrary : endured first → ¬ endured second) :
    ¬ (∀ k, endured k) := fun all => contrary (all _) (all _)

/-- III.46.6, arg. 1. The first objection infers greater pain in certain martyrs from reported severity and duration. Its inference is conditional on these comparisons being enough to order the whole suffering of distinct people. -/
theorem the_comparison_with_martyrs_assumes_that_body_and_duration_determine_the_whole_ordering
    {P : Type}
    (martyr christ : P)
    (harsher longer suffersMore : P → P → Prop)
    (report : harsher martyr christ ∧ longer martyr christ)
    (comparison : ∀ p q, harsher p q → longer p q → suffersMore p q) :
    suffersMore martyr christ := comparison _ _ report.1 report.2

/-- III.46.6, ad 1. The reply limits the objection to bodily injury, one cause of sensory pain. An order of exterior burden can differ from an order that includes interior sorrow, susceptibility, and the lack of mitigation. A pair differing in those orders refutes their universal identification. -/
theorem a_comparison_which_holds_for_one_cause_need_not_hold_across_the_whole_suffering
    {P : Type}
    (martyr christ : P)
    (greaterExterior greaterTotal : P → P → Prop)
    (exterior : greaterExterior martyr christ)
    (allCauses : ¬ greaterTotal martyr christ) :
    ¬ (∀ p q, greaterExterior p q → greaterTotal p q) := fun rule => allCauses (rule _ _ exterior)

/-- III.46.6, arg. 2. The objection invokes the Stoic rejection of sorrow in the wise and Aristotle’s mean. Under the stronger Stoic assumption wisdom excludes sorrow altogether, whereas a rational mean alone need not imply this premise. -/
theorem identifying_virtue_with_absence_of_all_sorrow_would_rule_out_a_great_sorrow_in_christ
    {P : Type}
    (christ : P)
    (wise grieves : P → Prop)
    (perfection : wise christ)
    (stoic : ∀ p, wise p → ¬ grieves p) :
    ¬ grieves christ := stoic _ perfection

/-- III.46.6, ad 2. The reply expressly recalls the moral mean. I–II.64.1 supplies the absence of excess and deficiency when the actual response equals what reason calls for. Relative to ordinary grief this amount can be greater. The scale represents order, with no claim of measurement. Augustine City of God XIV.8–9 recognizes grief from right love. -/
theorem sorrow_can_be_great_in_amount_and_still_agree_with_its_rational_measure
    (ordinary actual due : Nat)
    (great : ordinary < actual)
    (proportion : actual = due) :
    ordinary < actual ∧ ¬ actual < due ∧ ¬ due < actual := ⟨great,(Aquinas.MoralVirtueMean.agreement_with_measure actual due).mp proportion⟩

/-- III.46.6, arg. 3. The objection adduces a separated soul and a counterfactual Adam. If greater sensitivity sufficed in all states to produce greater suffering, the assumed sensitive subject would outrank Christ. The reply challenges the domain and Adam’s antecedent passibility. -/
theorem the_objection_from_sensitivity_requires_both_a_cross_state_measure_and_a_subject_capable_of_suffering
    {P : Type}
    (candidate christ : P)
    (moreSensitive greaterPain : P → P → Prop)
    (suffers : P → Prop)
    (appraisal : moreSensitive candidate christ)
    (counterfactual : suffers candidate)
    (transfer : ∀ p q, moreSensitive p q → suffers p → greaterPain p q) :
    greaterPain candidate christ := transfer _ _ appraisal counterfactual

/-- III.46.6, ad 3. The reply restricts its superlative to the present life. A separated soul may fall outside that domain. The additional case of innocent Adam is counterfactual because on Aquinas’s account he was protected from bodily suffering before sin. -/
theorem a_maximum_restricted_to_the_present_life_makes_no_comparison_with_suffering_outside_that_state
    {P : Type}
    (christ separated : P)
    (inThisLife : P → Prop)
    (exceeds : P → P → Prop)
    (bounded : ∀ p, inThisLife p → ¬ exceeds p christ)
    (otherState : exceeds separated christ) :
    ¬ inThisLife separated ∧ ¬ (∀ p, ¬ exceeds p christ) := ⟨fun thisLife => bounded _ thisLife otherState,fun universal => universal _ otherState⟩

/-- III.46.6, arg. 4. The fourth objection contrasts a sinner losing grace with Christ losing bodily life. If rank of the single lost good settled the rank of grief, this ordering of the goods would suffice. Duration adds a second instance of the same assumption. -/
theorem ranking_sorrow_by_the_kind_of_good_forfeited_can_make_the_loss_of_grace_appear_greater
    {P G : Type}
    (sinner christ : P)
    (grace life : G)
    (loses : P → G → Prop)
    (better : G → G → Prop)
    (greaterGrief : P → P → Prop)
    (first : loses sinner grace)
    (second : loses christ life)
    (order : better grace life)
    (transfer : ∀ p q x y, loses p x → loses q y → better x y → greaterGrief p q) :
    greaterGrief sinner christ := transfer _ _ _ _ first second order

/-- III.46.6, ad 4. Aquinas includes the sins of all as objects of sorrow and the loss of Christ’s own life as an additional object. A sin of another which is distinct from this bodily deprivation demonstrates that comparing duration of the loss alone omits an object of grief. Aquinas also assigns weight to wisdom, charity, and dignity. -/
theorem grief_for_others_sins_gives_the_passion_an_object_beyond_the_loss_of_ones_own_life
    {E : Type}
    (lifeLoss anothersSin : E)
    (grievesOver : E → Prop)
    (mortality : grievesOver lifeLoss)
    (compassion : grievesOver anothersSin)
    (distinct : anothersSin ≠ lifeLoss) :
    (grievesOver lifeLoss ∧ grievesOver anothersSin) ∧ ¬ (∀ e, grievesOver e → e = lifeLoss) := ⟨⟨mortality,compassion⟩,fun all => distinct (all _ compassion)⟩

/-- III.46.6, arg. 5. The objector quotes Jeremiah’s image of the gentle lamb. If innocence reduced overall suffering without qualification, the innocent Christ could not exceed a guilty sufferer. The reply distinguishes the count of causes from felt injustice. -/
theorem the_argument_from_innocence_needs_an_inference_from_innocence_to_a_smaller_total_burden
    {P : Type}
    (christ offender : P)
    (innocent guilty : P → Prop)
    (suffersMore : P → P → Prop)
    (jeremiah : innocent christ)
    (contrastingCase : guilty offender)
    (restriction : ∀ p q, innocent p → guilty q → ¬ suffersMore p q) :
    ¬ suffersMore christ offender := restriction _ _ jeremiah contrastingCase

/-- III.46.6, ad 5. A guilty person may grieve at fault and penalty. For an innocent person personal fault supplies no object, while recognition of an undeserved injury contributes to grief. Distinct causal grounds prevent a count of faults from deciding the intensity. -/
theorem innocence_can_remove_grief_for_ones_own_fault_while_leaving_a_distinct_ground_of_grief_in_undeserved_harm
    {P : Type}
    (subject : P)
    (innocent personalFault perceivedUndeserved grievesAtInjustice : P → Prop)
    (integrity : innocent subject)
    (innocence : ∀ p, innocent p → ¬ personalFault p)
    (appraisal : perceivedUndeserved subject)
    (compassion : ∀ p, perceivedUndeserved p → grievesAtInjustice p) :
    (¬ personalFault subject ∧ grievesAtInjustice subject) ∧ ¬ (∀ p, grievesAtInjustice p → personalFault p) := by
  have blameless := innocence _ integrity
  have grief := compassion _ appraisal
  exact ⟨⟨blameless,grief⟩,fun all => blameless (all _ grief)⟩

/-- III.46.6, arg. 6. The objection appeals to the divine person’s efficacy and excludes superfluity. To infer that a greater suffering would lack purpose it needs a rule that every increment beyond simple sufficiency is superfluous. -/
theorem sufficiency_of_the_least_suffering_makes_greater_suffering_superfluous_only_if_bare_efficacy_exhausts_the_end
    {M : Type}
    (least greater : M)
    (sufficient superfluous : M → Prop)
    (exceeds : M → M → Prop)
    (power : sufficient least)
    (comparison : exceeds greater least)
    (premise : ∀ a b, sufficient a → exceeds b a → superfluous b) :
    superfluous greater := premise _ _ power comparison

/-- III.46.6, ad 6. The reply distinguishes efficacy from the divine person and proportion of satisfaction in the human nature. Once the selected end requires both, a lesser course adequate under the first description yet lacking the second cannot supply the whole specified end. -/
theorem a_means_adequate_by_power_can_lack_the_further_proportion_specified_by_the_choice_of_justice
    {M : Type}
    (least : M)
    (adequateByPower proportionateAsHuman fulfillsChosenEnd : M → Prop)
    (efficacy : adequateByPower least)
    (distinction : ¬ proportionateAsHuman least)
    (endRule : ∀ m, fulfillsChosenEnd m → proportionateAsHuman m) :
    (adequateByPower least ∧ ¬ fulfillsChosenEnd least) ∧ ¬ (∀ m, adequateByPower m → fulfillsChosenEnd m) := by
  have limited := fun (h : fulfillsChosenEnd least) => distinction (endRule _ h)
  exact ⟨⟨efficacy,limited⟩,fun all => limited (all _ efficacy)⟩

/-- III.46.6, s. c.. Lamentations 1:12 gives voice to afflicted Jerusalem. Aquinas expressly takes the words in the person of Christ. Construing the rhetorical question as a denial of an equal within the proposed range excludes a particular equal in that range. The appropriation and rhetorical construal are interpretive premises. -/
theorem the_lament_appropriated_to_christ_has_a_named_speaker_and_a_qualified_range_of_comparison
    {P : Type}
    (christ other : P)
    (inRange : P → Prop)
    (equalSorrow : P → P → Prop)
    (comparison : inRange other)
    (reading : ¬ (∃ p, inRange p ∧ equalSorrow p christ)) :
    ¬ equalSorrow other christ := fun peer => reading ⟨other,comparison,peer⟩

end Aquinas.TheScopeOfSufferingAndTheMeasureOfSorrow
