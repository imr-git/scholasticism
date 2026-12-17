import Scholasticism.Aquinas.PraiseCorrectionAndTheOccasionOfAnotherPersonsFaultDisputed
import Scholasticism.Aquinas.ContentionAndCompany

namespace Aquinas.QuarrelsTheirCausesAndDifferentMeasuresOfGravityDisputed

/-- II-II.116.1, arg. 1. The objector associates quarrelling with contention and discord. The inference to opposition to charity requires that this act of contradiction count as discord in the relevant sense. -/
theorem an_argument_from_discord_depends_on_identifying_verbal_quarrelling_with_the_loss_of_union_in_the_will
    {A : Type}
    (quarrels discord opposesCharity : A → Prop)
    (dispute : A)
    (act : quarrels dispute)
    (classification : ∀ a, quarrels a → discord a)
    (opposition : ∀ a, discord a → opposesCharity a) :
    opposesCharity dispute := opposition dispute (classification dispute act)

/-- II-II.116.1, arg. 2. The objection cites Proverbs 26 on anger kindling a quarrel. The inference to opposition to meekness requires transferring the classification of a cause to its effect. -/
theorem the_objection_from_proverbs_transfers_the_opposition_of_anger_to_the_quarrel_it_occasioned
    {A : Type}
    (fromAnger againstMeekness : A → Prop)
    (dispute : A)
    (proverb : fromAnger dispute)
    (transfer : ∀ a, fromAnger a → againstMeekness a) :
    againstMeekness dispute := transfer dispute proverb

/-- II-II.116.1, arg. 3. The objection cites James 4. Aquinas disputes the assumption that the term names only the special desires moderated by temperance. -/
theorem the_argument_from_james_requires_a_specific_sense_of_concupiscence_to_classify_the_quarrel_under_intemperance
    {A : Type}
    (fromDesire fromIntemperateDesire againstTemperance : A → Prop)
    (dispute : A)
    (james : fromDesire dispute)
    (restrictedMeaning : ∀ a, fromDesire a → fromIntemperateDesire a)
    (opposition : ∀ a, fromIntemperateDesire a → againstTemperance a) :
    againstTemperance dispute := opposition dispute (restrictedMeaning dispute james)

/-- II-II.116.1, s. c.. The contrary cites Ethics 4 for the opposition to social friendliness. The formalization applies the answer’s argument to a contradiction aimed at causing needless distress. -/
theorem aristotles_opposition_to_affability_is_exemplified_by_contradiction_intended_to_distress
    {A : Type}
    (aimsToDistress needlessGrief affable : A → Prop)
    (dispute : A)
    (intention : aimsToDistress dispute)
    (motive : ∀ a, aimsToDistress a → needlessGrief a)
    (norm : ∀ a, affable a → ¬ needlessGrief a) :
    ¬ affable dispute := Aquinas.ContentionAndCompany.contradicting_to_distress_the_speaker_defeats_affable_conversation aimsToDistress needlessGrief affable dispute intention motive norm

/-- II-II.116.1, ad 1. The reply distinguishes contention in the setting of discord from litigium in the sense directed to distress. The model shows that the same kind of outward contradiction need not identify the two stated reasons. -/
theorem contradicting_because_of_discord_and_contradicting_to_grieve_another_differ_in_the_explanatory_condition
    {A : Type}
    (contradicts fromDiscord aimsAtDistress : A → Prop)
    (act : A)
    (outward : contradicts act)
    (purpose : aimsAtDistress act)
    (otherGroundAbsent : ¬ fromDiscord act) :
    contradicts act ∧ ¬ (∀ a, aimsAtDistress a → fromDiscord a) := ⟨outward,fun h => otherGroundAbsent (h act purpose)⟩

/-- II-II.116.1, ad 2. Aquinas notes that anger can cause the act and that other causes can do so too. Two such cases suffice to separate the nature of the act from this particular cause. -/
theorem one_act_type_can_have_different_causes_so_anger_is_not_necessary_for_a_quarrel
    {A : Type}
    (quarrel fromAnger : A → Prop)
    (angry other : A)
    (first : quarrel angry ∧ fromAnger angry)
    (second : quarrel other ∧ ¬ fromAnger other) :
    (∃ a, quarrel a ∧ fromAnger a) ∧ ¬ (∀ a, quarrel a → fromAnger a) := ⟨⟨angry,first⟩,fun h => second.2 (h other second.1)⟩

/-- II-II.116.1, ad 3. Aquinas reads James alongside the Gloss on Romans 7, where the prohibition of concupiscence encompasses evil broadly. A common origin can therefore be shared across different species. -/
theorem a_general_origin_in_disordered_desire_leaves_open_the_specific_kind_of_a_vice
    {A K : Type}
    (fromDesire : A → Prop)
    (kind : A → K)
    (first second : A)
    (one : fromDesire first)
    (other : fromDesire second)
    (distinct : kind first ≠ kind second) :
    ¬ (∀ a b, fromDesire a → fromDesire b → kind a = kind b) := fun h => distinct (h first second one other)

/-- II-II.116.2, arg. 1. The objection invokes Isaiah 3 about praise that misleads. Its ranking takes the damage in that example to exceed the damage in the case compared and uses harm as a measure of gravity. -/
theorem ranking_flattery_by_the_harm_described_in_isaiah_requires_a_comparison_with_the_harm_of_quarrelling
    {A : Type}
    (harm gravity : A → Nat)
    (flattery quarrel : A)
    (isaiahComparison : harm quarrel < harm flattery)
    (measure : ∀ a b, harm a < harm b → gravity a < gravity b) :
    gravity quarrel < gravity flattery := measure quarrel flattery isaiahComparison

/-- II-II.116.2, arg. 2. The objection invokes Aristotle regarding the disgrace of guile and contrasts this with open contradiction. The proof isolates the unestablished inference from greater disgrace to greater gravity. -/
theorem an_argument_from_the_disgrace_of_duplicity_to_gravity_requires_the_two_measures_to_agree
    {A : Type}
    (disgrace gravity : A → Nat)
    (flattery quarrel : A)
    (comparison : disgrace quarrel < disgrace flattery)
    (transfer : ∀ a b, disgrace a < disgrace b → gravity a < gravity b) :
    gravity quarrel < gravity flattery := transfer quarrel flattery comparison

/-- II-II.116.2, arg. 3. The objector invokes the shame felt about being called a flatterer. The earlier comparison of injuries displayed the extra premise needed to infer relative gravity from relative shame. Substitution gives the present argument. -/
theorem the_earlier_argument_from_felt_shame_requires_the_same_ranking_assumption_in_the_comparison_of_social_faults
    {A : Type}
    (shame gravity : A → Nat)
    (flattery quarrel : A)
    (felt : shame quarrel < shame flattery)
    (proposed : ∀ a b, shame a < shame b → gravity a < gravity b) :
    gravity quarrel < gravity flattery := Aquinas.ComparisonOfLossShameAndPersonalInjuryDisputed.the_objection_from_shame_needs_shame_to_rank_actions_in_the_same_order_as_moral_gravity shame gravity flattery quarrel felt proposed

/-- II-II.116.2, s. c.. The contrary cites the requirements for a bishop in 1 Timothy 3 and for the Lord’s servant in 2 Timothy 2. Its comparative conclusion needs a premise linking opposition to this state to greater gravity. -/
theorem the_contrary_reads_the_pastoral_epistles_as_evidence_concerning_quarrels_and_spiritual_office
    {A : Type}
    (lessCompatibleWithOffice graver : A → A → Prop)
    (quarrel flattery : A)
    (pastoralComparison : lessCompatibleWithOffice quarrel flattery)
    (criterion : ∀ a b, lessCompatibleWithOffice a b → graver a b) :
    graver quarrel flattery := criterion quarrel flattery pastoralComparison

/-- II-II.116.2, ad 1. Aquinas invokes the earlier comparison under equal conditions. -/
theorem the_earlier_comparison_of_equal_property_loss_with_an_added_personal_injury_preserves_its_order_under_a_common_base (common lesser greater : Nat) (judgment : lesser < greater) :
    common + lesser < common + greater :=
  Aquinas.ComparisonOfLossShameAndPersonalInjuryDisputed.when_the_added_personal_injury_outweighs_fraud_a_common_property_loss_preserves_that_comparison common lesser greater judgment

/-- II-II.116.2, ad 2. Aquinas distinguishes the judgment of what is unbecoming from the judgment of a fault’s gravity, which can be increased by greater contempt. Opposite strict comparisons refute the identification of the two scales. -/
theorem a_reversal_between_disgrace_and_gravity_refutes_an_unqualified_comparison_by_disgrace
    {A : Type}
    (disgrace gravity : A → Nat)
    (flattery quarrel : A)
    (lessDecorous : disgrace quarrel < disgrace flattery)
    (greaterContempt : gravity flattery < gravity quarrel) :
    ¬ (∀ a b, disgrace a < disgrace b → gravity a < gravity b) := Aquinas.ComparisonOfLossShameAndPersonalInjuryDisputed.social_admiration_can_reverse_the_order_of_felt_shame_relative_to_moral_gravity disgrace gravity quarrel flattery lessDecorous greaterContempt

/-- II-II.116.2, ad 3. The reply explains the reported shame about flattery from its unbecoming character. The example checks a reversed order for gravity and shame, with shame corresponding to the disgrace assigned. -/
theorem felt_shame_can_track_disgrace_even_where_the_graver_wrong_elicits_less_shame
    {A : Type}
    (shame disgrace gravity : A → Nat)
    (flattery quarrel : A)
    (tracks : ∀ a, shame a = disgrace a)
    (greaterDisgrace : disgrace quarrel < disgrace flattery)
    (heavier : gravity flattery < gravity quarrel) :
    shame quarrel < shame flattery ∧ gravity flattery < gravity quarrel := ⟨by simpa [tracks] using greaterDisgrace,heavier⟩

end Aquinas.QuarrelsTheirCausesAndDifferentMeasuresOfGravityDisputed
