import Scholasticism.Aquinas.TheMeasureOfAngerThePenaltyAndTheVirtuousActDisputed

namespace Aquinas.EquityRestraintAndTheMotivesForRelievingHarmDisputed

/-- II-II.157.3, arg. 1. The objection cites Aristotle and the earlier place of equity under justice. The exclusion requires an additional assumption that a judgment regulated by equity receives no concurrent contribution from an allied virtue of restraint. -/
theorem classifying_every_mitigated_penalty_exclusively_under_equity_would_exclude_a_contribution_from_temperance
    {A : Type}
    (mitigates equitable allowsRestraint : A → Prop)
    (decision : A)
    (relief : mitigates decision)
    (equity : ∀ a, mitigates a → equitable a)
    (exclusive : ∀ a, equitable a → ¬ allowsRestraint a) :
    ¬ allowsRestraint decision := exclusive decision (equity decision relief)

/-- II-II.157.3, arg. 2. The objection invokes the difference between the matter of sensory desire and that of anger or penalty. The earlier objection in question 143 supplies this result under its own same-matter criterion. -/
theorem an_identical_matter_requirement_excludes_clemency_from_the_parts_of_temperance
    {V : Type}
    (tactile partOfTemperance : V → Prop)
    (clem : V)
    (difference : ¬ tactile clem)
    (required : ∀ v, partOfTemperance v → tactile v) :
    ¬ partOfTemperance clem := Aquinas.PartsOfTemperance.requiring_identical_matter_would_exclude_clemency tactile partOfTemperance clem difference required

/-- II-II.157.3, arg. 3. The objection turns Seneca’s language of unsoundness into opposition to prudence. An affective failure compatible with retaining deliberative capacity suffices to separate the two uses of the term. This is an ethical distinction in the source. -/
theorem calling_cruel_delight_unsound_does_not_of_itself_establish_loss_of_the_use_of_reason
    {P : Type}
    (lacksHumaneFeeling retainsReason : P → Prop)
    (agent : P)
    (affect : lacksHumaneFeeling agent)
    (capacity : retainsReason agent) :
    ¬ (∀ p, lacksHumaneFeeling p → ¬ retainsReason p) := fun h => h agent affect capacity

/-- II-II.157.3, s. c.. The contrary joins Seneca’s description of clemency as restraint of an authority and Cicero’s classification under temperance. Sharing that mode across distinct matters is precisely the alliance previously established. -/
theorem senecas_restraint_of_authority_and_ciceros_classification_can_agree_across_different_subject_matters
    {V : Type}
    (restrains tactile allied : V → Prop)
    (clem : V)
    (seneca : restrains clem)
    (distinctMatter : ¬ tactile clem)
    (mode : ∀ v, restrains v → allied v) :
    ∃ v, allied v ∧ ¬ tactile v := Aquinas.PartsOfTemperance.clemency_shares_a_mode_of_restraint_without_sharing_tactile_matter restrains tactile allied clem seneca distinctMatter mode

/-- II-II.157.3, ad 1. The reply identifies the lawgiver’s intention as equity’s concern when the written schedule calls for more than is due. Clemency concerns the judge’s moderation in the use of authority. The earlier theorem locates the equitable aspect within justice even when both descriptions apply. -/
theorem the_same_mitigation_can_follow_the_lawgivers_intention_and_express_the_judges_restraint
    {A : Type}
    (equity servesDue isJustice governsLetter restrains : A → Prop)
    (mitigation : A)
    (intention : equity mitigation)
    (right : ∀ a, equity a → servesDue a)
    (genus : ∀ a, servesDue a → isJustice a)
    (direction : ∀ a, equity a → governsLetter a)
    (affect : restrains mitigation) :
    (isJustice mitigation ∧ governsLetter mitigation) ∧ restrains mitigation := ⟨Aquinas.EquityAndTheLetter.equity_can_be_justice_and_govern_a_particular_application_of_the_letter equity servesDue isJustice governsLetter mitigation intention right genus direction,affect⟩

/-- II-II.157.3, ad 2. Aquinas determines the relation of a secondary virtue chiefly by the manner of its act. On the form-of-restraint account the conjunction of the two temperance alliances is the earlier body’s result. -/
theorem the_form_of_restraint_can_be_shared_by_both_virtues_despite_a_distinction_of_subject_matter
    {V : Type}
    (restrains allied : V → Prop)
    (clem meek : V)
    (penalty : restrains clem)
    (anger : restrains meek)
    (mode : ∀ v, restrains v → allied v) :
    allied clem ∧ allied meek := Aquinas.ClemencyAndMeekness.virtues_concerning_penalty_and_anger_can_share_temperances_mode restrains allied clem meek penalty anger mode

/-- II-II.157.3, ad 3. Aquinas reads Seneca’s remark about delighting in the suffering of others as describing a failure of ordinary human fellow feeling. Having the use of reason separates this affective failure from the cognitive incapacity considered by the objector. -/
theorem the_defect_opposed_to_humane_affection_and_the_defect_opposed_to_prudence_have_distinct_criteria
    {P : Type}
    (delightsInSuffering humane usesReason cognitiveIncapacity : P → Prop)
    (person : P)
    (delight : delightsInSuffering person)
    (opposed : ∀ p, delightsInSuffering p → ¬ humane p)
    (capacity : usesReason person)
    (loss : ∀ p, cognitiveIncapacity p → ¬ usesReason p) :
    ¬ humane person ∧ ¬ cognitiveIncapacity person := ⟨opposed person delight,fun h => loss person h capacity⟩

/-- II-II.157.4, arg. 1. James, Sirach and the example of Moses in Dionysius connect meekness with hearing or knowing God. If the contribution is removal of an obstacle, it does not establish the immediate union with the good required by the absolute ranking. -/
theorem preparation_to_receive_the_word_does_not_by_itself_secure_unqualified_primacy
    {V : Type}
    (removesObstacle directlyUnites highest : V → Prop)
    (meek : V)
    (receptivity : removesObstacle meek)
    (indirect : ¬ directlyUnites meek)
    (criterion : ∀ v, highest v → directlyUnites v) :
    ∃ v, removesObstacle v ∧ ¬ highest v := Aquinas.ClemencyAndMeekness.removing_an_obstacle_to_good_does_not_make_a_virtue_supreme_simply removesObstacle directlyUnites highest meek receptivity indirect criterion

/-- II-II.157.4, arg. 2. Matthew commends imitation of Christ’s meekness, and Proverbs associates clemency with a stable throne. The inference from a virtue’s acceptability to its outstripping every rival requires a comparative premise beyond these commendations. -/
theorem praise_from_god_and_neighbor_only_yields_supremacy_given_a_comparative_rule
    {V : Type}
    (praisedByGod praisedByPeople supreme : V → Prop)
    (meek charity : V)
    (commendation : praisedByGod meek ∧ praisedByPeople meek)
    (other : supreme charity)
    (distinct : meek ≠ charity)
    (uniqueness : ∀ v w, supreme v → supreme w → v = w) :
    praisedByGod meek ∧ praisedByPeople meek ∧ ¬ supreme meek := ⟨commendation.1,commendation.2,fun h => distinct (uniqueness meek charity h other)⟩

/-- II-II.157.4, arg. 3. The objection joins Augustine on overcoming evil by good with a gloss on First Timothy. The earlier mercy objection exposes the needed scope premise. A further identification of piety with meekness would be required to transfer that ranking to meekness. -/
theorem the_gloss_on_piety_gives_a_ranking_across_all_virtues_only_on_the_unrestricted_reading_used_in_the_earlier_mercy_objection
    {V : Type}
    (virtue withinDiscipline fallsUnderPiety : V → Prop)
    (scope : ∀ v, virtue v → withinDiscipline v)
    (gloss : ∀ v, withinDiscipline v → fallsUnderPiety v) :
    ∀ v, virtue v → fallsUnderPiety v := Aquinas.SufferingCompassionAndMercyDisputed.the_gloss_on_first_timothy_yields_a_universal_ranking_under_an_unrestricted_scope_for_christian_discipline virtue withinDiscipline fallsUnderPiety scope gloss

/-- II-II.157.4, s. c.. The contrary observes that these virtues are annexed to another regarded as more principal. With an actual strictly higher term, a virtue fails the test of having none above it. -/
theorem attachment_to_a_principal_virtue_supplies_a_higher_term_in_the_contrarys_ordering
    {V : Type}
    (annexed higher : V → V → Prop)
    (clem temperance : V)
    (place : annexed clem temperance)
    (principal : ∀ v w, annexed v w → higher w v) :
    ¬ (∀ w, ¬ higher w clem) := fun h => h temperance (principal clem temperance place)

/-- II-II.157.4, ad 1. Aquinas uses Augustine to distinguish refusing a text because its admonition is unwelcome from humbly acknowledging incomplete understanding. Refraining from angry contradiction is compatible with still having something to learn. -/
theorem resisting_scripture_because_of_anger_can_be_removed_as_an_obstacle_even_when_understanding_remains_incomplete
    {P : Type}
    (grasps refusesFromAnger preparedToHear : P → Prop)
    (reader : P)
    (obscurity : ¬ grasps reader)
    (receptivity : ¬ refusesFromAnger reader)
    (preparation : ∀ p, ¬ refusesFromAnger p → preparedToHear p) :
    ∃ p, preparedToHear p ∧ ¬ grasps p := ⟨reader,preparation reader receptivity,obscurity⟩

/-- II-II.157.4, ad 2. Aquinas accounts for the acceptability of clemency by its convergence with charity in preventing harm to the neighbor. His earlier same-effect distinction applies to two sources of that relief. -/
theorem charity_and_clemency_can_share_the_effect_of_sparing_a_neighbor_distress_while_differing_in_immediate_object
    {V O E : Type}
    (immediate : V → O)
    (contributes : V → E → Prop)
    (charity clem : V)
    (relief : E)
    (motives : immediate charity ≠ immediate clem)
    (agreement : contributes charity relief ∧ contributes clem relief) :
    ∃ e, contributes charity e ∧ contributes clem e ∧ charity ≠ clem := Aquinas.ClemencyAndMeekness.meekness_and_clemency_can_contribute_to_a_common_outcome_by_different_routes immediate contributes charity clem relief motives agreement

/-- II-II.157.4, ad 3. The reply explicitly invokes the earlier account of mercy. Sorrow at a friend’s distress follows from their union in love. Reverence motivates piety, restraint of anger motivates meekness, and a judgment about due measure characterizes clemency. -/
theorem friendship_makes_the_neighbors_distress_a_motive_for_mercy_in_a_way_distinct_from_restraint_of_anger
    {P E : Type}
    (united : P → P → Prop)
    (suffers sorrows : P → E → Prop)
    (self friend : P)
    (affliction : E)
    (friendship : united self friend)
    (loss : suffers friend affliction)
    (communion : ∀ p q e, united p q → suffers q e → sorrows p e) :
    sorrows self affliction := Aquinas.CharityAndMercy.union_in_love_can_make_anothers_distress_ones_own united suffers sorrows self friend affliction friendship loss communion

end Aquinas.EquityRestraintAndTheMotivesForRelievingHarmDisputed
