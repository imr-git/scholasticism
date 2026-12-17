import Scholasticism.Aquinas.TheGreatDeedAndTheHonorGivenForItDisputed

namespace Aquinas.TheMeanInGreatThingsAndTheConnectionOfVirtuousHabitsDisputed

/-- II-II.129.3, arg. 1. The objector juxtaposes Aristotle’s references to the mean and to the greatest things. To infer a contradiction requires identifying magnitude of the object with how far the assessment departs from what is due. -/
theorem calling_the_greatest_undertaking_an_extreme_excludes_a_mean_only_if_both_comparisons_use_one_scale
    {A : Type}
    (greatInObject exceedsMeasure virtuous : A → Prop)
    (act : A)
    (magnitude : greatInObject act)
    (commonScale : ∀ a, greatInObject a → exceedsMeasure a)
    (virtueRule : ∀ a, virtuous a → ¬ exceedsMeasure a) :
    ¬ virtuous act := fun h => virtueRule act h (commonScale act magnitude)

/-- II-II.129.3, arg. 2. The objector points to an agent who rightly claims no more than the modest things of which the agent is worthy. The example conflicts with the claim that every virtuous person actually undertakes great works, a reading of the connection of virtues the reply corrects. -/
theorem the_connection_of_habits_does_not_yield_universal_actual_performance_of_great_works
    {P : Type}
    (virtuous undertakesGreatWorks : P → Prop)
    (person : P)
    (proportion : virtuous person)
    (limits : ¬ undertakesGreatWorks person) :
    ¬ (∀ p, virtuous p → undertakesGreatWorks p) := fun h => limits (h person proportion)

/-- II-II.129.3, arg. 3. The objection quotes Aristotle on the speech and movement of the magnanimous person. The inference from those bodily descriptions to the exclusion of virtue requires a premise against any bodily concomitant of a quality of mind. -/
theorem a_reported_bodily_accompaniment_excludes_a_mental_habit_only_if_the_two_descriptions_are_incompatible
    {H : Type}
    (hasBodilyAccompaniment qualityOfMind : H → Prop)
    (magnanimity : H)
    (description : hasBodilyAccompaniment magnanimity)
    (exclusion : ∀ h, hasBodilyAccompaniment h → ¬ qualityOfMind h) :
    ¬ qualityOfMind magnanimity := exclusion magnanimity description

/-- II-II.129.3, arg. 4. The objection invokes both humility’s low estimate and magnanimity’s high estimate. They exclude one another if they concern the same object under the same comparison. The reply distinguishes divine gifts from personal shortcomings. -/
theorem the_objection_from_humility_requires_opposite_assessments_of_oneself_under_the_same_respect
    {R : Type}
    (judgedGreat judgedSmall : R → Prop)
    (respect : R)
    (great : judgedGreat respect)
    (opposed : ∀ r, judgedGreat r → ¬ judgedSmall r) :
    ¬ judgedSmall respect := opposed respect great

/-- II-II.129.3, arg. 5. The objector adduces five features from Aristotle, concerning benefactors, activity, understatement, sociability and apparently unproductive goods. The argument needs the alleged negative feature to be integral to magnanimity in precisely that sense. -/
theorem a_blamed_feature_would_exclude_virtue_if_it_belonged_to_magnanimity_under_the_blamed_description
    {H F : Type}
    (entails : H → F → Prop)
    (vicious : F → Prop)
    (virtue : H → Prop)
    (magnanimity : H)
    (ingratitude : F)
    (reading : entails magnanimity ingratitude)
    (defect : vicious ingratitude)
    (exclusion : ∀ h f, virtue h → entails h f → ¬ vicious f) :
    ¬ virtue magnanimity := fun h => exclusion magnanimity ingratitude h reading defect

/-- II-II.129.3, s. c.. The contrary cites 2 Maccabees 14 on greatness of spirit among Judas’s companions. The step from that praise to virtue is explained in the answer by the rational measure of the act concerning great honor. -/
theorem the_praise_in_second_maccabees_is_read_through_the_rational_good_of_a_proportionate_undertaking
    {A : Type}
    (proportionateToGreatHonor preservesReasonedGood goodAct : A → Prop)
    (response : A)
    (honor : proportionateToGreatHonor response)
    (measure : ∀ a, proportionateToGreatHonor a → preservesReasonedGood a)
    (worth : ∀ a, preservesReasonedGood a → goodAct a) :
    goodAct response := Aquinas.MagnanimityAndHonor.reasoned_measure_in_great_honors_supplies_the_good_of_magnanimity proportionateToGreatHonor preservesReasonedGood goodAct response honor measure worth

/-- II-II.129.3, ad 1. Aquinas distinguishes extremity in the size of the undertaking from the mean in relation to the agent’s deserts. On an ordered illustrative scale, a great but accurate assessment involves neither deficiency nor excess. The scale encodes the comparison, not human worth. -/
theorem a_great_claim_can_remain_at_the_rational_mean_if_it_equals_what_is_due
    (claim due threshold : Nat)
    (magnitude : threshold < claim)
    (agreement : claim = due) :
    threshold < claim ∧ (¬ claim < due ∧ ¬ due < claim) := ⟨magnitude,(Aquinas.MoralVirtueMean.agreement_with_measure claim due).mp agreement⟩

/-- II-II.129.3, ad 2. Aquinas distinguishes acquired or proximate disposition from actually carrying out every act. The earlier theorem on connected perfect moral habits yields the named habit under its premises, while the absence of a suitable present occasion can still be retained. -/
theorem the_connection_of_habits_through_prudence_is_compatible_with_the_absence_of_a_present_occasion_for_magnanimity
    {P V : Type}
    (hasPerfect rightEnd : P → V → Prop)
    (prudent hasOccasion : P → Prop)
    (person : P)
    (knownVirtue magnanimity : V)
    (possessed : hasPerfect person knownVirtue)
    (choice : ∀ x v, hasPerfect x v → prudent x)
    (principles : ∀ x, prudent x → ∀ v, rightEnd x v)
    (formation : ∀ x v, prudent x → rightEnd x v → hasPerfect x v)
    (noOccasion : ¬ hasOccasion person) :
    hasPerfect person magnanimity ∧ ¬ hasOccasion person := ⟨Aquinas.MoralVirtueConnection.perfect_moral_virtues_are_connected_through_prudence hasPerfect rightEnd prudent person knownVirtue possessed choice principles formation magnanimity,noOccasion⟩

/-- II-II.129.3, ad 3. Aquinas proposes a connection between attention to a few weighty matters and the bodily manner reported by Aristotle. He also allows a natural disposition. If the same manner has more than one cause, observing it alone does not prove a moral habit. The result treats the historical description as a proposed association. -/
theorem a_correlated_outward_manner_cannot_by_itself_establish_a_settled_disposition
    {P : Type}
    (reportedManner hasMoralHabit : P → Prop)
    (person : P)
    (appearance : reportedManner person)
    (otherExplanation : ¬ hasMoralHabit person) :
    ¬ (∀ p, reportedManner p → hasMoralHabit p) := fun h => otherExplanation (h person appearance)

/-- II-II.129.3, ad 4. Aquinas distinguishes divine gifts, considered under the capacity for worthy acts, from deficiencies that ground humility. He interprets the Psalm as distinguishing others’ moral defects from the respect due to their gifts. Difference of respect resolves the apparent contradiction. -/
theorem recognition_of_a_gift_and_recognition_of_a_defect_can_ground_both_magnanimity_and_humility
    {R : Type}
    (groundsHighEstimate groundsLowEstimate : R → Prop)
    (gift limitation : R)
    (giftRecognized : groundsHighEstimate gift)
    (defectRecognized : groundsLowEstimate limitation)
    (distinction : gift ≠ limitation) :
    ∃ a b, groundsHighEstimate a ∧ groundsLowEstimate b ∧ a ≠ b := ⟨gift,limitation,giftRecognized,defectRecognized,distinction⟩

/-- II-II.129.3, ad 5. Aquinas distinguishes understatement from false self-denial, gratitude from literal forgetfulness, and selectivity from idleness or flattery. Of his five examples the formal inference develops the third, using the earlier truthfulness result about a lesser disclosed and a greater undisclosed good. -/
theorem the_magnanimous_persons_selective_disclosure_can_remain_truthful_while_leaving_an_excellence_unmentioned
    {G : Type}
    (possessed disclosed : G → Prop)
    (lesser greater : G)
    (minorGood : possessed lesser ∧ disclosed lesser)
    (majorGood : possessed greater ∧ ¬ disclosed greater)
    (truthful : ∀ g, disclosed g → possessed g) :
    (∀ g, disclosed g → possessed g) ∧ (∃ g, disclosed g) ∧ (∃ g, possessed g ∧ ¬ disclosed g) := Aquinas.UnderstatementAndTruth.truthful_reticence_is_compatible_with_undisclosed_excellence possessed disclosed lesser greater minorGood majorGood truthful

/-- II-II.129.4, arg. 1. The objection cites Aristotle on doing what is great in each virtue. Its exclusion of a special virtue requires taking that expression as universal operation in their several proper matters. -/
theorem working_with_every_virtue_excludes_a_special_matter_only_if_indirect_connections_count_as_direct_operations
    {V : Type}
    (worksInEveryMatter hasSpecialMatter : V → Prop)
    (magnanimity : V)
    (reading : worksInEveryMatter magnanimity)
    (exclusion : ∀ v, worksInEveryMatter v → ¬ hasSpecialMatter v) :
    ¬ hasSpecialMatter magnanimity := exclusion magnanimity reading

/-- II-II.129.4, arg. 2. The objection names acts of prudence, justice, charity, liberality, truth and patience that Aristotle ascribes to the magnanimous person. To infer that magnanimity has no special matter it must treat attribution under distinct descriptions as identity of specific matter. -/
theorem the_attribution_of_acts_of_several_virtues_excludes_a_special_virtue_only_if_every_attribution_is_under_the_same_description
    {V : Type}
    (associatedWithManyActs special : V → Prop)
    (magnanimity : V)
    (examples : associatedWithManyActs magnanimity)
    (exclusivity : ∀ v, associatedWithManyActs v → ¬ special v) :
    ¬ special magnanimity := exclusivity magnanimity examples

/-- II-II.129.4, arg. 3. The objection combines the imagery of Isaiah 61 and Aristotle’s description of magnanimity as an ornament of virtue. An inference from adorning every virtue to being a general virtue requires a rule connecting those descriptions. -/
theorem the_image_of_an_ornament_does_not_establish_that_the_virtue_itself_is_universal_without_a_further_premise
    {V : Type}
    (adornsAll general : V → Prop)
    (magnanimity : V)
    (aristotle : adornsAll magnanimity)
    (transfer : ∀ v, adornsAll v → general v) :
    general magnanimity := transfer magnanimity aristotle

/-- II-II.129.4, s. c.. The contrary cites Ethics II, which distinguishes magnanimity from other virtues. The answer relates it indirectly to the whole company of the virtues by honor as their reward. The earlier witness-elimination argument gives this extension without identity of their matters. -/
theorem a_virtue_with_a_defined_matter_can_relate_indirectly_to_many_virtues_through_the_honors_they_receive
    {V H : Type}
    (honoredBy : V → H → Prop)
    (matter : H → Prop)
    (indirectlyConcerns : V → Prop)
    (reward : ∀ v, ∃ h, honoredBy v h)
    (shared : ∀ v h, honoredBy v h → matter h)
    (connection : ∀ v h, honoredBy v h → matter h → indirectlyConcerns v) :
    ∀ v, indirectlyConcerns v := Aquinas.MagnanimityAndHonor.a_special_virtue_about_honor_can_relate_to_all_virtues_indirectly honoredBy matter indirectlyConcerns reward shared connection

/-- II-II.129.4, ad 1. Aquinas explains why acts from different virtues enter the comparison. Their common relation is to great honor as due to a great work, not to a single species of act. -/
theorem a_great_work_of_any_virtue_can_fall_within_magnanimitys_concern_through_the_honor_it_deserves
    {A H : Type}
    (greatDeed : A → Prop)
    (deserves : A → H → Prop)
    (greatHonor : H → Prop)
    (concernsMagnanimity : A → Prop)
    (deed : A)
    (magnitude : greatDeed deed)
    (reward : ∀ a, greatDeed a → ∃ h, deserves a h ∧ greatHonor h)
    (relation : ∀ a h, deserves a h → greatHonor h → concernsMagnanimity a) :
    concernsMagnanimity deed := by
  obtain ⟨h,d,g⟩ := reward deed magnitude
  exact relation deed h d g

/-- II-II.129.4, ad 2. Aquinas distinguishes the excellence of giving from the particular grounds on which an act of beneficence is governed by another virtue. The same act can be described through the recipient’s good and the excellence of generosity. -/
theorem readiness_to_benefit_another_can_belong_to_more_than_one_virtue_under_different_aspects
    {A : Type}
    (servesNeighbor manifestsExcellence relatedToCharity relatedToMagnanimity : A → Prop)
    (gift : A)
    (beneficence : servesNeighbor gift)
    (greatness : manifestsExcellence gift)
    (love : ∀ a, servesNeighbor a → relatedToCharity a)
    (matter : ∀ a, manifestsExcellence a → relatedToMagnanimity a) :
    relatedToCharity gift ∧ relatedToMagnanimity gift := ⟨love gift beneficence,matter gift greatness⟩

/-- II-II.129.4, ad 3. Aquinas distinguishes the beauty proper to the act under its own virtue from an additional excellence owing to its greatness. An act that is fitting in its own species while modest in scale supplies a counterexample to identifying these two respects. -/
theorem the_excellence_of_scale_is_an_addition_to_the_good_proper_to_an_acts_own_species
    {A : Type}
    (excellentInItsKind greatInScale : A → Prop)
    (modestAct : A)
    (properGood : excellentInItsKind modestAct)
    (limitedScope : ¬ greatInScale modestAct) :
    ¬ (∀ a, excellentInItsKind a → greatInScale a) := fun h => limitedScope (h modestAct properGood)

end Aquinas.TheMeanInGreatThingsAndTheConnectionOfVirtuousHabitsDisputed
