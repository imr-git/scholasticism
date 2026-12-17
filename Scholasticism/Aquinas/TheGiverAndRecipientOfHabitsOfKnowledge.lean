import Scholasticism.Aquinas.ReceptivePowerImagesAndTheUseOfReason

namespace Aquinas.TheGiverAndRecipientOfHabitsOfKnowledge

/-- III.11.4, arg. 1. The objection treats the inferior rank of human nature as decisive for every perfection it can receive. The response adds the giver as a principle of comparison. -/
theorem the_order_of_natures_governs_the_comparative_rank_of_perfections_if_the_recipient_alone_measures_them
    {S : Type}
    (angel soul : S)
    (superiorNature superiorKnowledge : S → S → Prop)
    (rank : superiorNature angel soul)
    (proportion : ∀ s t, superiorNature s t → superiorKnowledge s t) :
    superiorKnowledge angel soul := proportion angel soul rank

/-- III.11.4, arg. 2. An angel does not use discourse in the human manner. To compare both knowledges without qualification requires that the nondiscursive mode determine the entire rank. -/
theorem discursive_use_establishes_an_inferiority_of_knowledge_if_it_measures_the_knowledge_as_a_whole
    {S : Type}
    (angel soul : S)
    (discursive : S → Prop)
    (superior : S → S → Prop)
    (human : discursive soul)
    (angelic : ¬ discursive angel)
    (measure : ∀ s t, ¬ discursive s → discursive t → superior s t) :
    superior angel soul := measure angel soul angelic human

/-- III.11.4, arg. 3. The soul is the act of a body and can turn to images. Its lesser immateriality as recipient is used to compare perfection in the objection. -/
theorem the_argument_from_immateriality_attributes_the_recipients_bodily_relation_to_the_knowledge_as_a_whole
    {S : Type}
    (angel soul : S)
    (bodilyMode : S → Prop)
    (moreImmaterial superior : S → S → Prop)
    (human : bodilyMode soul)
    (angelic : ¬ bodilyMode angel)
    (comparison : ∀ x y, ¬ bodilyMode x → bodilyMode y → moreImmaterial x y)
    (measure : ∀ x y, moreImmaterial x y → superior x y) :
    superior angel soul := measure angel soul (comparison angel soul angelic human)

/-- III.11.4, s. c.. Hebrews 2 combines abasement and the Passion with glory and honor. Aquinas draws the exclusion of knowledge by restricting the respect in which the verse makes Christ lower than the angels. -/
theorem the_inferiority_read_in_hebrews_is_restricted_to_suffering_death_on_the_counterarguments_reading
    {R : Type}
    (suffering knowledge : R)
    (below : R → Prop)
    (hebrews : below suffering)
    (restriction : ∀ r, below r → r = suffering)
    (distinct : knowledge ≠ suffering) :
    below suffering ∧ ¬ below knowledge := ⟨hebrews,fun h => distinct (restriction knowledge h)⟩

/-- III.11.5, arg. 1. The objection prefers actual knowing to habitual possession absolutely. Its inference needs superiority in actuality to remove possession that allows intervals without attention. -/
theorem the_demand_for_constant_actual_attention_requires_comparing_every_mode_by_the_absolute_maximum
    (perfect alwaysAttending habitualWithInterval : Prop)
    (fullness : perfect)
    (measure : perfect → alwaysAttending)
    (interval : habitualWithInterval → ¬ alwaysAttending) :
    ¬ habitualWithInterval := fun h => interval h (measure fullness)

/-- III.11.5, ad 1. The reply assigns unceasing actual vision to the first mode, and perfection proportioned to human nature to the second. A phase without actual consideration in infused knowing need not interrupt what is seen in the Word. -/
theorem uninterrupted_vision_and_the_highest_human_mode_of_infused_knowledge_can_belong_to_distinct_acts
    {T K : Type}
    (occasion : T)
    (vision infused : K)
    (actual : K → T → Prop)
    (humanlyPerfect : K → Prop)
    (word : ∀ t, actual vision t)
    (ordinary : humanlyPerfect infused)
    (interval : ¬ actual infused occasion) :
    (actual vision occasion ∧ humanlyPerfect infused) ∧ vision ≠ infused := ⟨⟨word occasion,ordinary⟩,fun same => interval (same ▸ word occasion)⟩

/-- III.11.5, arg. 2. The objection assumes that failure to enumerate every object would make a habit pointless. The answer measures use by the requirements of the time and business at hand. -/
theorem an_untraversed_case_makes_a_habit_useless_only_if_every_case_must_be_actualized
    {O : Type}
    (within exercised : O → Prop)
    (useful : Prop)
    (notTraversed : ∃ x, within x ∧ ¬ exercised x)
    (demand : useful → ∀ x, within x → exercised x) :
    ¬ useful := fun h => notTraversed.elim fun x missed => missed.2 (demand h x missed.1)

/-- III.11.5, arg. 3. The objector argues from a habit perfecting its bearer to an absolute comparison. The reply examines the distinction between substantial and qualified goodness. -/
theorem if_every_perfection_outranks_its_subject_absolutely_a_created_habit_would_outrank_christs_soul
    {X : Type}
    (soul habit : X)
    (perfects superior : X → X → Prop)
    (present : X → Prop)
    (functionOfHabit : present habit → perfects habit soul)
    (absoluteRank : ∀ x y, perfects x y → superior x y)
    (objection : ¬ superior habit soul) :
    ¬ present habit := fun h => objection (absoluteRank habit soul (functionOfHabit h))

/-- III.11.5, ad 3. Aquinas distinguishes the goodness of a substance from that of an accident by which the substance is made good. Improvement of the subject gives no independent absolute nobility to the habit. -/
theorem a_habit_can_perfect_the_soul_in_a_respect_while_depending_on_its_subject_for_its_goodness
    {X : Type}
    (habit soul : X)
    (improves dependsOn outranks : X → X → Prop)
    (perfection : improves habit soul)
    (accident : dependsOn habit soul)
    (dependence : ∀ x y, dependsOn x y → ¬ outranks x y) :
    (improves habit soul ∧ ¬ outranks habit soul) ∧ ¬ (∀ x y, improves x y → outranks x y) := by
  have h := dependence habit soul accident
  exact ⟨⟨perfection,h⟩,fun all => h (all habit soul perfection)⟩

/-- III.11.5, s. c.. The souls share a specific nature, and the infused knowledge compared here is taken univocally with human knowledge. This supplies the common genus. -/
theorem a_univocal_account_of_created_human_knowing_preserves_its_habitual_genus
    {K G : Type}
    (human christ : K)
    (genus : K → G)
    (habit : G)
    (sameHumanAccount : K → K → Prop)
    (comparison : sameHumanAccount christ human)
    (univocal : ∀ x y, sameHumanAccount x y → genus x = genus y)
    (familiar : genus human = habit) :
    genus christ = habit := (univocal christ human comparison).trans familiar

/-- III.11.6, arg. 1. The comparison with more universal angelic forms gives an ordering by unity. A further premise interprets maximal unity as exactly one habit. -/
theorem greater_unity_of_more_perfect_knowing_yields_just_one_habit_only_if_maximum_unity_means_numerical_singleness
    {H : Type}
    (present : H → Prop)
    (mostPerfect mostUnified : Prop)
    (fullness : mostPerfect)
    (rank : mostPerfect → mostUnified)
    (meaning : mostUnified → ∀ x y, present x → present y → x = y) :
    ¬ (∃ x y, present x ∧ present y ∧ x ≠ y) := fun ⟨x,y,h,k,ne⟩ => ne (meaning (rank fullness) x y h k)

/-- III.11.6, arg. 2. Hebrews 12 calls Jesus the author of faith. The objection takes the reference to be to infused human knowledge and transfers to it the unity of the derivative habit. -/
theorem unity_of_our_faith_forces_unity_of_the_source_habit_only_on_a_rule_transferring_numeric_unity_to_its_author
    {K : Type}
    (faith infused : K)
    (fromSource : K → K → Prop)
    (singleHabit : K → Prop)
    (hebrewsReading : fromSource faith infused)
    (unity : singleHabit faith)
    (transfer : ∀ x y, fromSource x y → singleHabit x → singleHabit y) :
    singleHabit infused := transfer faith infused hebrewsReading unity

/-- III.11.6, ad 2. The reply reads Hebrews 12 of Christ’s simply one divine knowledge. The reference fixes the source of faith, leaving the number of infused human habits to the different principles of their specification. -/
theorem the_first_truth_on_which_faith_rests_identifies_a_divine_source_without_identifying_the_distinct_human_habits
    {K : Type}
    (firstTruth divine infused : K)
    (restsOn originOfFaith : K → Prop)
    (single : K → Prop)
    (faith : restsOn firstTruth)
    (source : ∀ k, restsOn k → originOfFaith k)
    (identity : firstTruth = divine)
    (simple : single divine)
    (distinct : infused ≠ divine) :
    (originOfFaith divine ∧ single divine) ∧ infused ≠ firstTruth := ⟨⟨identity ▸ source firstTruth faith,simple⟩,fun e => distinct (e.trans identity)⟩

/-- III.11.6, arg. 3. The objection counts the common infused light as the formal account determining each habit. The reply requires specific intelligible forms for proper knowledge. -/
theorem the_same_infused_light_equates_habits_if_the_light_is_the_sole_principle_of_specification
    {O L H : Type}
    (light : O → L)
    (habit : O → H)
    (a b : O)
    (common : light a = light b)
    (solePrinciple : ∀ x y, light x = light y → habit x = habit y) :
    habit a = habit b := solePrinciple a b common

/-- III.11.6, ad 1. The divine source explains excellence. The human mode receives distinct forms for distinct scientific subjects. Both facts can hold in the same mind. -/
theorem a_single_sources_superiority_can_coexist_with_multiple_habits_in_a_recipient_using_particular_species
    {O H G : Type}
    (a b : O)
    (genus : O → G)
    (habit : O → H)
    (subjectOf : H → G)
    (excellentSource : Prop)
    (giver : excellentSource)
    (classified : ∀ x, subjectOf (habit x) = genus x)
    (distinct : genus a ≠ genus b) :
    excellentSource ∧ habit a ≠ habit b := ⟨giver,Aquinas.InfusedAndAcquiredKnowledge.different_genera_require_distinct_habits a b genus habit subjectOf classified distinct⟩

/-- III.11.6, ad 3. One light can illuminate two objects while the specific forms by which they are properly known belong to different orders. The witness refutes individuation of habits solely by illuminating light. -/
theorem one_common_light_without_one_specific_subject_allows_distinct_habits_for_proper_knowledge
    {O F L H : Type}
    (a b : O)
    (form : O → F)
    (light : O → L)
    (habit : O → H)
    (properOf : H → F)
    (illumination : light a = light b)
    (forms : form a ≠ form b)
    (specific : ∀ x, properOf (habit x) = form x) :
    (light a = light b ∧ habit a ≠ habit b) ∧ ¬ (∀ x y, light x = light y → habit x = habit y) := by
  have d := fun e => forms ((specific a).symm.trans ((congrArg properOf e).trans (specific b)))
  exact ⟨⟨illumination,d⟩,fun all => d (all a b illumination)⟩

/-- III.11.6, s. c.. Zechariah supplies several eyes on the single stone. The Christological and cognitive interpretations still require distinct signs here to signify different habitual dispositions. -/
theorem the_several_eyes_of_one_stone_support_several_habits_in_one_bearer_on_the_given_interpretation
    {E H : Type}
    (firstEye secondEye : E)
    (onStone : E → Prop)
    (signifies : E → H)
    (inChrist : H → Prop)
    (eyes : onStone firstEye ∧ onStone secondEye)
    (distinguish : signifies firstEye ≠ signifies secondEye)
    (reading : ∀ e, onStone e → inChrist (signifies e)) :
    ∃ h k, inChrist h ∧ inChrist k ∧ h ≠ k := ⟨signifies firstEye,signifies secondEye,reading firstEye eyes.1,reading secondEye eyes.2,distinguish⟩

end Aquinas.TheGiverAndRecipientOfHabitsOfKnowledge
