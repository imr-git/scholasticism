import Scholasticism.Aquinas.MoralCeremonies
import Scholasticism.Aquinas.FurtherMoralPreceptsAndTheMeaningsOfJustification

namespace Aquinas.PreparationsForWorshipAndTheChangingReferenceOfFigures

/-- I-II.101.1, arg. 1. The objector classifies food, mixed fabrics and fringes by eliminating moral and judicial rules. Calling them unrelated to worship yields its alleged counterexample. -/
theorem the_food_and_clothing_rules_would_disprove_a_worship_definition_if_the_indirect_preparation_of_worshippers_were_excluded
    {P : Type}
    (garment : P)
    (moral judicial ceremonial directsToCult : P → Prop)
    (alternatives : moral garment ∨ judicial garment ∨ ceremonial garment)
    (elimination : ¬ moral garment ∧ ¬ judicial garment)
    (narrow : ¬ directsToCult garment) :
    ceremonial garment ∧ ¬ (∀ p, ceremonial p → directsToCult p) := by
  have rite := alternatives.resolve_left elimination.1 |>.resolve_left elimination.2
  exact ⟨rite,fun all => narrow (all garment rite)⟩

/-- I-II.101.1, ad 1. Preparatory acts fall within a discipline concerned with their end. Aquinas applies this to prescriptions which make ministers fit for worship, distinguishing them from the immediate act of sacrifice. -/
theorem clothing_or_food_can_be_ordered_to_worship_through_the_fitness_of_the_worshipper_without_being_an_offering
    {P : Type}
    (garment offering : P)
    (preparesFit immediate relatedToCult ceremonial : P → Prop)
    (preparation : preparesFit garment ∧ ¬ immediate garment)
    (offeringCase : immediate offering)
    (endOfArt : ∀ p, preparesFit p → relatedToCult p)
    (classification : ∀ p, relatedToCult p → ceremonial p) :
    (relatedToCult garment ∧ ceremonial garment ∧ ¬ immediate garment) ∧ garment ≠ offering := by
  have h := endOfArt garment preparation.1
  exact ⟨⟨h,classification garment h,preparation.2⟩,fun e => preparation.2 (e.symm ▸ offeringCase)⟩

/-- I-II.101.1, arg. 2. The objector treats a conjectured derivation from candles at a feast as restricting all ceremony to festal practice. -/
theorem the_proposed_derivation_from_festal_candles_would_exclude_other_acts_of_worship_if_it_fixed_the_extension_of_ceremony
    {P : Type}
    (ordinaryRite : P)
    (belongsToWorship festal ceremonial : P → Prop)
    (outsideFeast : belongsToWorship ordinaryRite ∧ ¬ festal ordinaryRite)
    (etymology : ∀ p, ceremonial p → festal p) :
    (belongsToWorship ordinaryRite ∧ ¬ ceremonial ordinaryRite) ∧ ¬ (∀ p, belongsToWorship p → ceremonial p) := by
  have n := fun h => outsideFeast.2 (etymology ordinaryRite h)
  exact ⟨⟨outsideFeast.1,n⟩,fun all => n (all ordinaryRite outsideFeast.1)⟩

/-- I-II.101.1, ad 2. Leviticus 24 supplies an olive-oil lamp. Under a distinction of fuel this defeats a universal identification of cultic lights with candles. Aquinas separately allows a representative role for feasts because rites were then observed with especial care. -/
theorem the_olive_oil_lamp_in_leviticus_does_not_establish_that_the_cultic_lights_were_wax_candles
    {L : Type}
    (lamp : L)
    (cultLight oilLamp waxCandle : L → Prop)
    (leviticus : cultLight lamp ∧ oilLamp lamp)
    (fuels : ∀ l, oilLamp l → ¬ waxCandle l) :
    (cultLight lamp ∧ ¬ waxCandle lamp) ∧ ¬ (∀ l, cultLight l → waxCandle l) := by
  have n := fuels lamp leviticus.2
  exact ⟨⟨leviticus.1,n⟩,fun all => n (all lamp leviticus.1)⟩

/-- I-II.101.1, arg. 3. The reported derivation uses Greek chaire and the idea of a rule of salvation. It includes too much if all rules of law serve salvation while only some directly order worship. -/
theorem taking_every_rule_of_salvation_as_ceremonial_would_include_commands_beyond_the_cult
    {P : Type}
    (judicial : P)
    (salutary ceremonial directsWorship : P → Prop)
    (scopeCase : salutary judicial ∧ ¬ directsWorship judicial)
    (etymology : ∀ p, salutary p → ceremonial p) :
    ceremonial judicial ∧ ¬ (∀ p, ceremonial p → directsWorship p) := by
  have h := etymology judicial scopeCase.1
  exact ⟨h,fun all => scopeCase.2 (all judicial h)⟩

/-- I-II.101.1, ad 3. Aquinas calls the name Latin. He allows that an ordering to God can give some ordinances a special claim to the generic description of a rule of salvation. -/
theorem the_christian_claim_that_salvation_is_from_god_can_explain_an_emphatic_use_of_rule_of_salvation_without_turning_it_into_a_greek_etymology
    {P : Type}
    (cult civil : P)
    (orderedToGod promotesSalvation speciallySoCalled : P → Prop)
    (laws : promotesSalvation cult ∧ promotesSalvation civil)
    (special : orderedToGod cult ∧ ¬ orderedToGod civil)
    (naming : ∀ p, orderedToGod p → speciallySoCalled p) :
    (promotesSalvation cult ∧ speciallySoCalled cult) ∧ (promotesSalvation civil ∧ ¬ orderedToGod civil) ∧ cult ≠ civil := ⟨⟨laws.1,naming cult special.1⟩,⟨laws.2,special.2⟩,fun e => special.2 (e ▸ special.1)⟩

/-- I-II.101.1, arg. 4. The objection attributes an opacity criterion to Rabbi Moses. It observes that reasons for the Sabbath, Passover and Tabernacles are given in the law. Its challenge is to the equivalence with worship. -/
theorem known_reasons_for_passover_and_the_sabbath_challenge_identification_of_worship_with_ordinances_whose_reason_is_unmanifest
    {P : Type}
    (passover sabbath : P)
    (servesCult statedReason ceremonial : P → Prop)
    (feasts : servesCult passover ∧ servesCult sabbath)
    (reasons : statedReason passover ∧ statedReason sabbath)
    (narrow : ∀ p, ceremonial p → ¬ statedReason p) :
    (¬ ceremonial passover ∧ ¬ ceremonial sabbath) ∧ ¬ (∀ p, servesCult p → ceremonial p) := by
  have n := fun h => narrow passover h reasons.1
  exact ⟨⟨n,fun h => narrow sabbath h reasons.2⟩,fun all => n (all passover feasts.1)⟩

/-- I-II.101.1, ad 4. Maimonides distinguishes reasons known to us from hidden ones. Aquinas makes relative obscurity a consequence of a figurative relation, allowing a disclosed historical reason to coexist with it. -/
theorem the_obscurity_of_a_figurative_rationale_can_coexist_with_a_disclosed_reason_for_a_rite_and_does_not_define_its_relation_to_worship
    {P : Type}
    (feast : P)
    (servesWorship historicalExplained figuralDepth notFullyManifest : P → Prop)
    (cult : servesWorship feast)
    (lawText : historicalExplained feast)
    (figuration : figuralDepth feast)
    (limitation : ∀ p, figuralDepth p → notFullyManifest p) :
    (servesWorship feast ∧ historicalExplained feast ∧ notFullyManifest feast) ∧ ¬ (∀ p, notFullyManifest p → ¬ historicalExplained p) := by
  have h := limitation feast figuration
  exact ⟨⟨cult,lawText,h⟩,fun all => all feast h lawText⟩

/-- I-II.101.1, s. c.. In Exodus 18:19–20 Jethro addresses Moses concerning the people’s matters before God and the rites they are to learn. The conjunction connects the roles without identifying being a representative with every act of instruction. -/
theorem jethros_two_instructions_join_mosess_representative_office_before_god_to_his_teaching_of_the_rites
    {P R : Type}
    (moses : P)
    (rite : R)
    (standsBeforeGod : P → Prop)
    (mustTeach chargedToPresent : P → R → Prop)
    (revealedPractice : R → Prop)
    (advice : standsBeforeGod moses ∧ mustTeach moses rite)
    (subjectMatter : revealedPractice rite)
    (instruction : ∀ p r, mustTeach p r → revealedPractice r → chargedToPresent p r) :
    ∃ p, standsBeforeGod p ∧ chargedToPresent p rite := ⟨moses,advice.1,instruction moses rite advice.2 subjectMatter⟩

/-- I-II.101.1, co.. The prior proof about a ceremonial determination is applied to the division between direction of worship and direction of relations to neighbors. It establishes a derived regulation with a determinate choice and the scope of its worship classification. -/
theorem specifying_a_mode_of_worship_can_give_a_rule_a_ceremonial_character_even_though_the_mode_is_not_deducible_from_the_general_natural_duty
    {P : Type}
    (rite : P)
    (determines derived deduced externalAct ceremonial directsWorship : P → Prop)
    (selection : determines rite)
    (derivation : ∀ p, determines p → derived p)
    (openChoice : ¬ deduced rite)
    (outward : ∀ p, determines p → externalAct p)
    (classification : ∀ p, determines p → externalAct p → ceremonial p)
    (formalEnd : ∀ p, ceremonial p → directsWorship p) :
    (ceremonial rite ∧ directsWorship rite) ∧ (derived rite ∧ ¬ deduced rite) := by
  have prior := Aquinas.OneEndMoralInstructionAndDeterminationsOfWorship.a_ceremonial_determination_can_particularize_worship_while_the_natural_duty_to_worship_remains_moral rite determines derived deduced externalAct ceremonial selection derivation openChoice outward classification
  exact ⟨⟨prior.2,formalEnd rite prior.2⟩,prior.1⟩

/-- I-II.101.2, arg. 1. The objection invokes Augustine’s pedagogy and Isidore’s requirement of clarity in a law. It assumes that when a figurative referent is left unexpounded the command cannot be intelligible to the audience. -/
theorem the_duty_of_the_teacher_to_be_understood_rules_out_an_unexplained_figure_only_if_no_learner_can_receive_anything_through_it
    {P : Type}
    (figure : P)
    (explicitlyExplained intelligible fittingInstruction : P → Prop)
    (unexplained : ¬ explicitlyExplained figure)
    (reading : ∀ p, intelligible p → explicitlyExplained p)
    (pedagogy : ∀ p, fittingInstruction p → intelligible p) :
    ¬ fittingInstruction figure := fun h => unexplained (reading figure (pedagogy figure h))

/-- I-II.101.2, ad 1. Aquinas takes the audience’s capacity as the limit on what should be declared openly. Serving God under a figure can yield implicit knowledge of a mystery before sufficient capacity for its full explanation. -/
theorem implicit_knowledge_in_the_observance_of_a_figure_can_be_within_capacity_when_a_full_exposition_would_exceed_it
    {P : Type}
    (worshipper : P)
    (observes knowsImplicitly canGraspFully taughtFully : P → Prop)
    (service : observes worshipper)
    (capacity : ¬ canGraspFully worshipper)
    (figure : ∀ p, observes p → knowsImplicitly p)
    (fitting : ∀ p, taughtFully p → canGraspFully p) :
    (knowsImplicitly worshipper ∧ ¬ taughtFully worshipper) ∧ ¬ (∀ p, knowsImplicitly p → canGraspFully p) := by
  have h := figure worshipper service
  exact ⟨⟨h,fun f => capacity (fitting worshipper f)⟩,fun all => capacity (all worshipper h)⟩

/-- I-II.101.2, arg. 2. The objection passes from historical theater’s representation of deeds to the claim that all enacted representation is unsuitable in worship. -/
theorem the_theatrical_objection_requires_the_representative_feature_of_a_performance_to_exhaust_its_moral_description
    {A : Type}
    (rite : A)
    (represents theatrical fittingCult : A → Prop)
    (figure : represents rite)
    (assimilation : ∀ a, represents a → theatrical a)
    (decorum : ∀ a, theatrical a → ¬ fittingCult a) :
    ¬ fittingCult rite := decorum rite (assimilation rite figure)

/-- I-II.101.2, ad 2. Aquinas compares poetry and divine revelation in their use of sensible figures. He attributes the former to a deficiency in the truth depicted and the latter to truth exceeding human comprehension. A common means thus leaves different accounts of its use. -/
theorem two_uses_of_sensible_representation_can_address_different_limits_in_what_reason_grasps
    {O : Type}
    (poetry divine : O)
    (deficient exceeds usesFigure : O → Prop)
    (poem : deficient poetry)
    (revelation : exceeds divine ∧ ¬ deficient divine)
    (poeticReason : ∀ obj, deficient obj → usesFigure obj)
    (divineReason : ∀ obj, exceeds obj → usesFigure obj) :
    (usesFigure poetry ∧ usesFigure divine) ∧ poetry ≠ divine ∧ ¬ (∀ obj, usesFigure obj → deficient obj) := by
  have d := divineReason divine revelation.1
  exact ⟨⟨poeticReason poetry poem,d⟩,fun e => revelation.2 (e ▸ poem),fun all => revelation.2 (all divine d)⟩

/-- I-II.101.2, arg. 3. Augustine’s Enchiridion names faith, hope and love. Because the commands for these virtues are not figurative the objector denies figurative ceremony, assuming the same description for every act of worship. -/
theorem the_primacy_of_faith_hope_and_charity_excludes_outward_figures_only_if_every_act_ordered_to_worship_is_one_of_the_inward_acts
    {A : Type}
    (rite : A)
    (worship inward figures : A → Prop)
    (subjectMatter : worship rite)
    (exhausts : ∀ a, worship a → inward a)
    (direct : ∀ a, inward a → ¬ figures a) :
    ¬ figures rite := direct rite (exhausts rite subjectMatter)

/-- I-II.101.2, ad 3. Aquinas restricts Augustine’s account to inward worship and affirms that outward observance is directed to it. Ordering a means to an end does not transfer that end’s lack of a figure to the means. -/
theorem an_exterior_rite_can_be_ordered_to_the_inward_worship_of_faith_hope_and_charity_without_being_identical_to_it
    {A : Type}
    (rite inwardAct : A)
    (orderedTo : A → A → Prop)
    (figurative : A → Prop)
    (direction : orderedTo rite inwardAct)
    (means : figurative rite)
    (endDatum : ¬ figurative inwardAct) :
    (orderedTo rite inwardAct ∧ rite ≠ inwardAct) ∧ ¬ (∀ a b, orderedTo a b → ¬ figurative b → ¬ figurative a) := ⟨⟨direction,fun e => endDatum (e ▸ means)⟩,fun all => all rite inwardAct direction endDatum means⟩

/-- I-II.101.2, arg. 4. John 4:24 supplies the demand. The objection moves from the distinction between figure and thing to an alleged opposition to truthful worship. -/
theorem the_demand_for_worship_in_spirit_and_truth_excludes_figures_only_if_a_figure_of_truth_is_incompatible_with_true_worship
    {A : Type}
    (rite : A)
    (fitting trueWorship figurative : A → Prop)
    (gospel : ∀ a, fitting a → trueWorship a)
    (opposition : ∀ a, figurative a → ¬ trueWorship a)
    (sign : figurative rite) :
    ¬ fitting rite := fun h => opposition rite sign (gospel rite h)

/-- I-II.101.2, ad 4. The reply emphasizes the advance in spiritual worship through Christ. Read with the main answer, this changes the reference of the rites to Christ while retaining an unfulfilled reference to future glory. -/
theorem fuller_access_to_interior_worship_through_christ_can_change_the_content_of_a_figure_while_glory_is_still_awaited
    {E : Type}
    (way glory : E)
    (madeManifest awaited : E → Prop)
    (christ : madeManifest way)
    (future : awaited glory)
    (limits : ∀ e, awaited e → ¬ madeManifest e) :
    (madeManifest way ∧ ¬ madeManifest glory) ∧ way ≠ glory := by
  have n := limits glory future
  exact ⟨⟨christ,n⟩,fun e => n (e ▸ christ)⟩

/-- I-II.101.2, s. c.. Colossians 2:16–17 supplies several kinds of observance under the image of shadow. The proof distinguishes the two types of occasion while establishing their shared direction to future goods. -/
theorem pauls_shadow_of_things_to_come_includes_food_festivals_and_sabbaths_in_a_common_prospective_relation
    {R : Type}
    (food sabbath : R)
    (shadow futureReference : R → Prop)
    (colossians : shadow food ∧ shadow sabbath)
    (signification : ∀ r, shadow r → futureReference r)
    (different : food ≠ sabbath) :
    ∃ a b, a ≠ b ∧ futureReference a ∧ futureReference b := ⟨food,sabbath,different,signification food colossians.1,signification sabbath colossians.2⟩

/-- I-II.101.2, co.. The earlier temporal result applies to the change from predicting Christ to commemorating him. The same end of glory remains future for the two states. Final vision supplies a third condition in which praise proceeds from sight. -/
theorem the_fulfilled_way_and_the_still_awaited_end_distinguish_christian_commemoration_from_twofold_mosaic_anticipation
    {R T : Type}
    (oldRite newRite : R)
    (future past : T)
    (referenceToChrist referenceToGlory : R → T)
    (oldWay : referenceToChrist oldRite = future)
    (newWay : referenceToChrist newRite = past)
    (distinctTimes : future ≠ past)
    (expectation : referenceToGlory oldRite = future ∧ referenceToGlory newRite = future) :
    oldRite ≠ newRite ∧ referenceToGlory oldRite = referenceToGlory newRite ∧ ¬ (∀ r, referenceToGlory r = future → referenceToChrist r = future) := by
  have distinct := Aquinas.MoralCeremonies.the_figure_changes_as_the_signified_event_is_fulfilled referenceToChrist oldRite newRite future past oldWay newWay distinctTimes
  exact ⟨distinct,expectation.1.trans expectation.2.symm,fun all => distinctTimes ((all newRite expectation.2).symm.trans newWay)⟩

end Aquinas.PreparationsForWorshipAndTheChangingReferenceOfFigures
