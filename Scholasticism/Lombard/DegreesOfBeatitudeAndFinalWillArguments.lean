import Scholasticism.Lombard.MercyTribunalAndManifestationArguments
namespace Lombard

/-- IV.49.1. Obtaining what one wrongly wills supplies a counterexample to the proposed criterion of happiness. SCTA pl-l4d49c1-d1e164, pl-l4d49c1-d1e170, pl-l4d49c1-d1e182. -/
theorem fulfillment_of_a_disordered_desire_does_not_suffice_for_happiness {Person : Type}
    (satisfied : Person)
    (obtainsDesired wantsWrongly happy : Person → Prop)
    (fulfillment : obtainsDesired satisfied)
    (disorder : wantsWrongly satisfied)
    (rectitude : ∀ p, happy p → ¬ wantsWrongly p) :
    ¬ (∀ p, obtainsDesired p → happy p) := by
  intro criterion
  exact rectitude satisfied (criterion satisfied fulfillment) disorder

/-- IV.49.1. The two communities are denied different necessary conditions for a new sin carried out. SCTA pl-l4d49c1-d1e115. -/
theorem the_two_cities_lack_distinct_conditions_for_carrying_out_a_new_sin {Person : Type}
    (blessed lost : Person)
    (willsSin canAct carriesOut : Person → Prop)
    (goodWill : ¬ willsSin blessed)
    (noCapacity : ¬ canAct lost)
    (intent : ∀ p, carriesOut p → willsSin p)
    (capacity : ∀ p, carriesOut p → canAct p) :
    ¬ carriesOut blessed ∧ ¬ carriesOut lost := by
  exact ⟨fun h => goodWill (intent blessed h), fun h => noCapacity (capacity lost h)⟩

/-- IV.49.4. The argument returns explicitly to IV.45.1 on increased joy and adds greater knowledge. SCTA pl-l4d49c4-d1e118. -/
theorem the_joy_of_the_intermediate_state_leaves_room_for_the_glory_of_resurrection {Stage : Type}
    (intermediate risen : Stage)
    (joy knowledge : Stage → Nat)
    (alreadyJoyful : 0 < joy intermediate)
    (augmentation : joy intermediate < joy risen)
    (fuller : knowledge intermediate < knowledge risen) :
    (0 < joy risen ∧ joy intermediate ≠ joy risen) ∧ knowledge intermediate < knowledge risen := by
  exact ⟨resurrection_brings_a_greater_joy_than_the_already_joyful_intermediate_state intermediate risen joy alreadyJoyful augmentation, fuller⟩

/-- IV.50.1. Lombard explicitly reopens the IV.49.1 distinction to test its compatibility with continuing evil will. SCTA pl-l4d50c1-d1e115, pl-l4d50c1-d1e118, pl-l4d50c1-d1e134, pl-l4d50c1-d1e146, pl-l4d50c1-d1e149, pl-l4d50c1-d1e152. -/
theorem the_absence_of_power_to_carry_out_a_new_sin_is_compatible_with_continuing_evil_will {Person : Type}
    (blessed lost : Person)
    (willsSin canAct carriesOut wayfarer newDemerit : Person → Prop)
    (goodWill : ¬ willsSin blessed)
    (noCapacity : ¬ canAct lost)
    (intent : ∀ p, carriesOut p → willsSin p)
    (capacity : ∀ p, carriesOut p → canAct p)
    (persists : willsSin lost)
    (afterDeath : ¬ wayfarer lost)
    (timeRule : ∀ p, newDemerit p → wayfarer p) :
    ¬ carriesOut lost ∧ willsSin lost ∧ ¬ newDemerit lost := by
  have cities := the_two_cities_lack_distinct_conditions_for_carrying_out_a_new_sin blessed lost willsSin canAct carriesOut goodWill noCapacity intent capacity
  exact ⟨cities.2, persists, fun h => afterDeath (timeRule lost h)⟩

/-- IV.50.2. Those still alive without the vision defeat its absence as a sufficient test of final outer darkness. SCTA pl-l4d50c2-d1e125, pl-l4d50c2-d1e143, pl-l4d50c2-d1e146. -/
theorem absence_of_the_face_to_face_vision_does_not_suffice_for_outer_darkness {Person : Type}
    (living : Person)
    (seesGod outerDarkness : Person → Prop)
    (noVision : ¬ seesGod living)
    (notFinallyExcluded : ¬ outerDarkness living) :
    ¬ (∀ p, ¬ seesGod p → outerDarkness p) := by
  intro definition
  exact notFinallyExcluded (definition living noVision)

/-- IV.50.3. Knowledge of living relatives can fall short of knowledge of their present affairs. SCTA pl-l4d50c3-d1e115, pl-l4d50c3-d1e118. -/
theorem knowing_ones_brothers_are_alive_does_not_include_knowing_all_their_present_affairs {Fact : Type}
    (brothersLive currentEvent : Fact)
    (knows concernsBrothers : Fact → Prop)
    (life : knows brothersLive)
    (detail : concernsBrothers currentEvent)
    (unknown : ¬ knows currentEvent) :
    knows brothersLive ∧ ¬ (∀ f, concernsBrothers f → knows f) := by
  exact ⟨life, fun all => unknown (all currentEvent detail)⟩

/-- IV.50.6. Conditional receptivity to release is compatible with no present wish against divine justice. SCTA pl-l4d50c6-d1e115, pl-l4d50c6-d1e118, pl-l4d50c6-d1e127, pl-l4d50c6-d1e131, pl-l4d50c6-d1e134. -/
theorem a_conditional_readiness_to_help_does_not_entail_an_actual_wish_against_justice {Case : Type}
    (finalState : Case)
    (justiceAdmits favorsRelease : Case → Prop)
    (condition : ∀ c, justiceAdmits c → favorsRelease c)
    (conformity : ∀ c, favorsRelease c → justiceAdmits c)
    (finalJudgment : ¬ justiceAdmits finalState) :
    (justiceAdmits finalState → favorsRelease finalState) ∧ ¬ favorsRelease finalState := by
  exact ⟨condition finalState, fun h => finalJudgment (conformity finalState h)⟩

/-- IV.49. Peter and Linus on the reported account. SCTA pl-l4d49c2-d1e115, pl-l4d49c2-d1e118, pl-l4d49c3-d1e115, pl-l4d49c3-d1e118, pl-l4d49c3-d1e130, pl-l4d49c3-d1e137, pl-l4d49c3-d1e140. -/
theorem equal_range_of_beatific_vision_and_joy_can_leave_unequal_clarity {Knower Object : Type}
    (peter linus : Knower)
    (trinity : Object)
    (knows : Knower → Object → Prop)
    (clarity : Knower → Object → Nat)
    (joy : Knower → Nat)
    (scope : ∀ x, knows linus x ↔ knows peter x)
    (degree : clarity linus trinity < clarity peter trinity)
    (parity : joy linus = joy peter) :
    joy linus = joy peter ∧ (∀ x, knows linus x ↔ knows peter x) ∧ ¬ (∀ x, clarity linus x = clarity peter x) := by
  have knowledge := coextensive_knowledge_does_not_require_equal_clarity_of_knowing peter linus trinity knows clarity scope degree
  exact ⟨parity, knowledge⟩

/-- IV.50. Before and after the judgment. SCTA pl-l4d50c2-d1e155, pl-l4d50c5-d1e115, pl-l4d50c5-d1e118, pl-l4d50c5-d1e121. -/
theorem the_later_visibility_relation_can_be_asymmetric_although_it_was_reciprocal_before_judgment {Person Time : Type}
    (blessed reproved : Person)
    (before after : Time)
    (sees : Time → Person → Person → Prop)
    (previous : sees before blessed reproved ∧ sees before reproved blessed)
    (later : sees after blessed reproved ∧ ¬ sees after reproved blessed) :
    before ≠ after ∧ ¬ (∀ p q, sees after p q → sees after q p) := by
  exact ⟨fun h => later.2 (h ▸ previous.2), fun symmetry => later.2 (symmetry blessed reproved later.1)⟩

/-- IV.49. The duration of punishment and variation of severity concern different respects. SCTA pl-l4d49c1-d1e115, pl-l4d49c1-d1e121. -/
theorem equal_duration_of_punishment_does_not_fix_its_degree {Person Duration : Type}
    (first second : Person)
    (eternal : Duration)
    (duration : Person → Duration)
    (severity : Person → Nat)
    (endlessOne : duration first = eternal)
    (endlessTwo : duration second = eternal)
    (levels : severity first < severity second) :
    duration first = duration second ∧ severity first ≠ severity second ∧ ¬ (∀ x y, duration x = duration y → severity x = severity y) := by
  have same := endlessOne.trans endlessTwo.symm
  have different := Nat.ne_of_lt levels
  exact ⟨same, different, fun equal => different (equal first second same)⟩

/-- IV.49. The householder’s payment signifies the same God enjoyed by all; mansions signify differences of clarity. SCTA pl-l4d49c1-d1e115, pl-l4d49c1-d1e121. -/
theorem one_denarius_and_many_mansions_are_compatible_when_the_common_reward_is_enjoyed_in_unequal_degrees {Person Good : Type}
    (first second : Person)
    (god : Good)
    (reward : Person → Good)
    (clarity : Person → Nat)
    (denarius : ∀ p, reward p = god)
    (mansions : clarity first < clarity second) :
    reward first = reward second ∧ ¬ (∀ p q, reward p = reward q → clarity p = clarity q) := by
  have one := (denarius first).trans (denarius second).symm
  exact ⟨one, fun all => (Nat.ne_of_lt mansions) (all first second one)⟩

/-- IV.49. Augustine marks the difference between something wholly unknown and disagreement over the good in which happiness consists. SCTA pl-l4d49c1-d1e149, pl-l4d49c1-d1e152, pl-l4d49c1-d1e164, pl-l4d49c1-d1e170, pl-l4d49c1-d1e182. -/
theorem universal_love_of_happiness_entails_acquaintance_with_its_description_even_where_its_location_is_disputed {Person Account : Type}
    (first second : Person)
    (wants knowsDescription : Person → Prop)
    (identifies : Person → Account)
    (universal : ∀ p, wants p)
    (acquaintance : ∀ p, wants p → knowsDescription p)
    (disagreement : identifies first ≠ identifies second) :
    (∀ p, knowsDescription p) ∧ ¬ (∀ p q, knowsDescription p → knowsDescription q → identifies p = identifies q) := by
  have known : ∀ p, knowsDescription p := fun p => acquaintance p (universal p)
  exact ⟨known, fun uniform => disagreement (uniform first second (known first) (known second))⟩

/-- IV.49. Augustine distinguishes possession of every object willed from rectitude of willing. SCTA pl-l4d49c1-d1e170, pl-l4d49c1-d1e182. -/
theorem the_two_conditions_for_happiness_exclude_both_an_unattained_good_and_a_fulfilled_disordered_desire {Person Good : Type}
    (happy : Person → Prop)
    (wills has : Person → Good → Prop)
    (good : Good → Prop)
    (lacking disordered : Person)
    (desired improper : Good)
    (complete : ∀ p, happy p → ∀ g, wills p g → has p g)
    (right : ∀ p, happy p → ∀ g, wills p g → good g)
    (desire : wills lacking desired)
    (missing : ¬ has lacking desired)
    (wrong : wills disordered improper)
    (gained : has disordered improper)
    (bad : ¬ good improper) :
    ¬ happy lacking ∧ (has disordered improper ∧ ¬ happy disordered) := by
  exact ⟨fun h => missing (complete lacking h desired desire), gained, fun h => bad (right disordered h improper wrong)⟩

/-- IV.49. The school moves from a universally known highest truth to all truths whose knowledge serves beatitude. SCTA pl-l4d49c2-d1e115, pl-l4d49c2-d1e118. -/
theorem knowing_the_trinity_covers_each_beatific_truth_on_the_reported_schools_assumption_about_their_order {Person Truth : Type}
    (trinity : Truth)
    (elect : Person → Prop)
    (beatific : Truth → Prop)
    (knows : Person → Truth → Prop)
    (containedIn : Truth → Truth → Prop)
    (vision : ∀ p, elect p → knows p trinity)
    (order : ∀ t, beatific t → containedIn t trinity)
    (disclosure : ∀ p t, elect p → knows p trinity → containedIn t trinity → knows p t) :
    ∀ p t, elect p → beatific t → knows p t := by
  intro p t belongs serves
  exact disclosure p t belongs (vision p belongs) (order t serves)

/-- IV.49. The first answer distinguishes equality of joy from equality of the complete beatific condition. SCTA pl-l4d49c3-d1e115, pl-l4d49c3-d1e118, pl-l4d49c3-d1e130, pl-l4d49c3-d1e137, pl-l4d49c3-d1e140, pl-l4d49c3-d1e143. -/
theorem equal_joy_in_others_goods_and_unequal_knowledge_admit_the_first_answer_about_degrees_of_beatitude {Person : Type}
    (first second : Person)
    (joy knowledge felicity : Person → Nat)
    (shared : joy first = joy second)
    (unequal : knowledge first ≠ knowledge second)
    (fullEquality : ∀ p q, felicity p = felicity q → knowledge p = knowledge q) :
    joy first = joy second ∧ felicity first ≠ felicity second := by
  exact ⟨shared, fun equal => unequal (fullEquality first second equal)⟩

/-- IV.49. Augustine offers a natural appetite or a deeper hidden cause, and treats completed embodiment as a glory. SCTA pl-l4d49c4-d1e134. -/
theorem the_natural_desire_to_animate_ones_body_is_a_proposed_explanation_of_a_limit_on_unembodied_contemplation {Stage : Type}
    (separated reunited : Stage)
    (unsettledAptitude attentionLimited : Stage → Prop)
    (desire : unsettledAptitude separated)
    (explanation : ∀ s, unsettledAptitude s → attentionLimited s)
    (perfection : ¬ attentionLimited reunited) :
    (attentionLimited separated ∧ ¬ attentionLimited reunited) ∧ separated ≠ reunited := by
  have impediment := explanation separated desire
  exact ⟨⟨impediment, perfection⟩, fun equal => perfection (equal ▸ impediment)⟩

/-- IV.50. The two schools classify the evil will differently, while Augustine distinguishes remorse from correction. SCTA pl-l4d50c1-d1e118, pl-l4d50c1-d1e124, pl-l4d50c1-d1e128, pl-l4d50c1-d1e131, pl-l4d50c1-d1e134, pl-l4d50c1-d1e146, pl-l4d50c1-d1e149, pl-l4d50c1-d1e152. -/
theorem the_two_readings_of_the_persistent_will_agree_on_penalty_and_exclude_a_new_merit_of_punishment {Person Reading : Type}
    (lost : Person)
    (first second : Reading)
    (countsAsSin : Reading → Prop)
    (repents corrects willIsPenalty wayfarer earns : Person → Prop)
    (alone : ¬ countsAsSin first)
    (alsoSin : countsAsSin second)
    (regret : repents lost)
    (fixed : ¬ corrects lost)
    (penal : willIsPenalty lost)
    (afterDeath : ¬ wayfarer lost)
    (timeOfMerit : ∀ p, earns p → wayfarer p) :
    first ≠ second ∧ (repents lost ∧ ¬ corrects lost) ∧ (willIsPenalty lost ∧ ¬ earns lost) := by
  exact ⟨fun equal => alone (equal ▸ alsoSin), ⟨regret, fixed⟩, penal, fun gain => afterDeath (timeOfMerit lost gain)⟩

/-- IV.50. Lombard raises three separate tests before distinguishing the final darkness. SCTA pl-l4d50c2-d1e146, pl-l4d50c2-d1e152, pl-l4d50c2-d1e155. -/
theorem three_features_already_present_in_life_cannot_separately_define_final_outer_darkness {Person : Type}
    (living sinner hater : Person)
    (seesGod finalDark remote hates : Person → Prop)
    (noVision : ¬ seesGod living)
    (first : ¬ finalDark living)
    (graveSin : remote sinner)
    (second : ¬ finalDark sinner)
    (enmity : hates hater)
    (third : ¬ finalDark hater) :
    ¬ (∀ p, ¬ seesGod p → finalDark p) ∧ ¬ (∀ p, remote p → finalDark p) ∧ ¬ (∀ p, hates p → finalDark p) := by
  have firstTest := absence_of_the_face_to_face_vision_does_not_suffice_for_outer_darkness living seesGod finalDark noVision first
  exact ⟨firstTest, fun all => second (all sinner graveSin), fun all => third (all hater enmity)⟩

/-- IV.50. The rich man’s inference requires the exhaustive alternatives of the argument and access to the relevant absence. SCTA pl-l4d50c3-d1e115, pl-l4d50c3-d1e118. -/
theorem absence_from_both_postmortem_receptions_can_ground_the_rich_mans_belief_his_brothers_live {Person Fact : Type}
    (brother : Person)
    (currentEvents : Fact)
    (alive lost atRest : Person → Prop)
    (knowsLiving : Person → Prop)
    (knows pertains : Fact → Prop)
    (exhaustive : ∀ p, alive p ∨ lost p ∨ atRest p)
    (missingLost : ¬ lost brother)
    (missingRest : ¬ atRest brother)
    (recognition : ∀ p, alive p → ¬ lost p → ¬ atRest p → knowsLiving p)
    (individual : pertains currentEvents)
    (unknown : ¬ knows currentEvents) :
    (alive brother ∧ knowsLiving brother) ∧ ¬ (∀ e, pertains e → knows e) := by
  have life : alive brother := (exhaustive brother).resolve_right (fun reception => reception.elim missingLost missingRest)
  exact ⟨⟨life, recognition brother life missingLost missingRest⟩, fun all => unknown (all currentEvents individual)⟩

/-- IV.50. Augustine reserves the interpretation of tongue, finger, bosom and flame. SCTA pl-l4d50c4-d1e115. -/
theorem the_certain_contrast_of_the_rich_man_and_lazarus_does_not_settle_the_corporeal_interpretation_of_the_images {Subject Person : Type}
    (dreamingSoul : Subject)
    (richMan lazarus : Person)
    (appearsToWalk bodyLikeness isBody : Subject → Prop)
    (inPain atRest : Person → Prop)
    (dream : appearsToWalk dreamingSoul)
    (image : ∀ s, appearsToWalk s → bodyLikeness s)
    (immaterial : ¬ isBody dreamingSoul)
    (distress : inPain richMan)
    (repose : atRest lazarus) :
    (inPain richMan ∧ atRest lazarus) ∧ ¬ (∀ s, bodyLikeness s → isBody s) := by
  have likenessArgument := the_bodylike_appearance_in_a_dream_does_not_require_that_the_departed_soul_itself_be_a_body dreamingSoul appearsToWalk bodyLikeness isBody dream image immaterial
  exact ⟨⟨distress, repose⟩, likenessArgument.2⟩

/-- IV.50. Lombard offers conditional welcome if justice permitted and inability even under a supposition of desire. SCTA pl-l4d50c6-d1e115, pl-l4d50c6-d1e118, pl-l4d50c6-d1e127, pl-l4d50c6-d1e131, pl-l4d50c6-d1e134. -/
theorem the_two_readings_of_wishing_to_cross_the_chasm_allow_no_actual_intercession_against_justice {Case : Type}
    (verdict : Case)
    (permits welcomes canAid : Case → Prop)
    (welcome : ∀ c, permits c → welcomes c)
    (conformity : ∀ c, welcomes c → permits c)
    (constraint : ∀ c, canAid c → permits c)
    (sentence : ¬ permits verdict) :
    (permits verdict → welcomes verdict) ∧ ¬ welcomes verdict ∧ (welcomes verdict → ¬ canAid verdict) := by
  have readiness := a_conditional_readiness_to_help_does_not_entail_an_actual_wish_against_justice verdict permits welcomes welcome conformity sentence
  exact ⟨readiness.1, readiness.2, fun _ aid => sentence (constraint verdict aid)⟩

/-- IV.50. The Master joins Gregory’s account of knowledge and gratitude to the prophetic comparison also found in Augustine and the gloss. SCTA pl-l4d50c7-d1e115, pl-l4d50c7-d1e118, pl-l4d50c7-d1e127, pl-l4d50c7-d1e134. -/
theorem gratitude_for_deliverance_can_accompany_knowledge_of_judgment_without_renewing_the_saints_affliction {Person : Type}
    (saint : Person)
    (recognizes praises recalls blessed afflicted : Person → Prop)
    (recognition : recognizes saint)
    (thanksgiving : ∀ p, recognizes p → praises p)
    (memory : ∀ p, praises p → recalls p)
    (glory : blessed saint)
    (peace : ∀ p, blessed p → ¬ afflicted p) :
    (recognizes saint ∧ praises saint) ∧ (recalls saint ∧ ¬ afflicted saint) := by
  have grateful := thanksgiving saint recognition
  have recollection := remembered_misery_can_explain_praise_without_renewing_the_affliction saint praises recalls blessed afflicted grateful memory glory peace
  exact ⟨⟨recognition, grateful⟩, recollection⟩

/-- IV.49. The Hosea gloss distinguishes a first coming in humility, a second manifestation recognizable by all, and a further manifestation to the elect after judgment. The reference to Jerome in Lombard requires an edition distinction. SCTA pl-l4d49c4-d1e124. -/
theorem the_third_day_of_the_hosea_gloss_adds_a_fuller_manifestation_after_judgment_to_the_two_earlier_stages {Observer : Type}
    (elect outsider : Observer)
    (seesPublicGlory seesFurtherGlory numberedWithElect : Observer → Prop)
    (public : ∀ p, seesPublicGlory p)
    (chosen : numberedWithElect elect)
    (outside : ¬ numberedWithElect outsider)
    (further : ∀ p, seesFurtherGlory p ↔ numberedWithElect p) :
    (seesPublicGlory elect ∧ seesFurtherGlory elect) ∧ (seesPublicGlory outsider ∧ ¬ seesFurtherGlory outsider) ∧ ¬ (∀ p, seesPublicGlory p → seesFurtherGlory p) := by
  have more := (further elect).2 chosen
  have limited : ¬ seesFurtherGlory outsider := fun h => outside ((further outsider).1 h)
  exact ⟨⟨public elect, more⟩, ⟨public outsider, limited⟩, fun all => limited (all outsider (public outsider))⟩

/-- IV.49. Augustine names the mind rapt away from the senses and the departed soul as two cases of vision below the measure of the angels. His alternative explanations leave open what precisely accounts for the difference. SCTA pl-l4d49c4-d1e134. -/
theorem the_loss_of_sensory_contact_in_rapture_and_departure_from_the_body_do_not_suffice_for_angelic_fullness {Stage : Type}
    (rapt departed risen : Stage)
    (withdrawn separated equalToAngels limitedAttention : Stage → Prop)
    (withdrawal : withdrawn rapt)
    (death : separated departed)
    (comparison : ¬ equalToAngels rapt ∧ ¬ equalToAngels departed)
    (restoration : equalToAngels risen)
    (attention : ∀ s, limitedAttention s → ¬ equalToAngels s) :
    (¬ (∀ s, withdrawn s → equalToAngels s) ∧ ¬ (∀ s, separated s → equalToAngels s)) ∧ (risen ≠ rapt ∧ risen ≠ departed) ∧ ¬ limitedAttention risen := by
  exact ⟨⟨(fun all => comparison.1 (all rapt withdrawal)), fun all => comparison.2 (all departed death)⟩, ⟨(fun same => comparison.1 (same ▸ restoration)), fun same => comparison.2 (same ▸ restoration)⟩, fun limited => attention risen limited restoration⟩

/-- IV.49. Augustine contrasts the burden of the present corruptible body with the ease of the spiritual body. His full text explicitly connects the present burden to the necessity of withdrawal in this rapture; that connecting clause is abbreviated in Lombard. SCTA pl-l4d49c4-d1e134. -/
theorem the_burden_of_governing_corruptible_flesh_supplies_a_reason_for_sensory_withdrawal_that_does_not_apply_to_the_spiritual_body {Stage : Type}
    (rapt risen : Stage)
    (burdensome perceivesThroughSenses seesHighest : Stage → Prop)
    (presentBurden : burdensome rapt)
    (vision : seesHighest rapt)
    (hindrance : ∀ s, burdensome s → perceivesThroughSenses s → ¬ seesHighest s)
    (futureVision : seesHighest risen)
    (futurePerception : perceivesThroughSenses risen) :
    (seesHighest rapt ∧ ¬ perceivesThroughSenses rapt) ∧ (seesHighest risen ∧ perceivesThroughSenses risen ∧ ¬ burdensome risen) ∧ ¬ (∀ s, seesHighest s → ¬ perceivesThroughSenses s) := by
  have withdrawal : ¬ perceivesThroughSenses rapt := fun contact => hindrance rapt presentBurden contact vision
  have ease : ¬ burdensome risen := fun burden => hindrance risen burden futurePerception futureVision
  exact ⟨⟨vision, withdrawal⟩, ⟨futureVision, futurePerception, ease⟩, fun always => always risen futureVision futurePerception⟩

/-- IV.49. In the next section of the source, Pauls uncertainty about embodiment during the rapture supplies a particular missing item of knowledge, while Augustine affirms it will not be missing after resurrection. SCTA pl-l4d49c4-d1e134. -/
theorem pauls_uncertainty_about_his_bodily_state_distinguishes_his_vision_from_perfected_knowledge_after_resurrection {Stage : Type}
    (rapt risen : Stage)
    (knowsBodilyState seesDivine perfectKnowledge : Stage → Prop)
    (rapture : seesDivine rapt)
    (ignorance : ¬ knowsBodilyState rapt)
    (resurrection : perfectKnowledge risen)
    (complete : ∀ s, perfectKnowledge s → knowsBodilyState s) :
    (seesDivine rapt ∧ ¬ perfectKnowledge rapt) ∧ knowsBodilyState risen ∧ rapt ≠ risen ∧ ¬ (∀ s, seesDivine s → perfectKnowledge s) := by
  have limited : ¬ perfectKnowledge rapt := fun perfect => ignorance (complete rapt perfect)
  exact ⟨⟨rapture, limited⟩, complete risen resurrection, (fun same => limited (same.symm ▸ resurrection)), fun all => limited (all rapt rapture)⟩

/-- IV.50. The opening answer contrasts spiritual dullness in this life with complete exclusion from divine and bodily light at the end. The two SCTA fragments are one continuous sentence. Each deprivation is kept distinct. SCTA pl-l4d50c2-d1e118, pl-l4d50c2-d1e121. -/
theorem present_blindness_of_mind_can_coexist_with_bodily_light_and_does_not_amount_to_the_complete_exclusion_in_the_opening_answer {State : Type}
    (present final : State)
    (blindInMind hasBodilyLight whollyOutsideDivineLight finalDarkness : State → Prop)
    (presentDisorder : blindInMind present)
    (daylight : hasBodilyLight present)
    (notWholly : ¬ whollyOutsideDivineLight present)
    (last : finalDarkness final)
    (complete : ∀ s, finalDarkness s → ¬ hasBodilyLight s ∧ whollyOutsideDivineLight s) :
    (blindInMind present ∧ hasBodilyLight present ∧ ¬ whollyOutsideDivineLight present) ∧ (¬ hasBodilyLight final ∧ whollyOutsideDivineLight final) ∧ present ≠ final ∧ ¬ (∀ s, blindInMind s → finalDarkness s) := by
  have excluded := complete final last
  have notFinal : ¬ finalDarkness present := fun dark => notWholly (complete present dark).2
  have distinct : present ≠ final := fun eq => notFinal (eq ▸ last)
  exact ⟨⟨presentDisorder,daylight,notWholly⟩,excluded,distinct,fun all => notFinal (all present presentDisorder)⟩

/-- IV.50. Augustine on Psalm 6:8 treats either divine anger or the speaker’s own anger. According to the second reading the troubled mind loses sight of an inward sun, not its continued existence. The Master keeps both readings in his Psalter but develops the former in the Sentences. SCTA pl-l4d50c2-d1e125, pl-l4d50c2-d1e143. -/
theorem the_eye_disturbed_by_anger_can_lose_its_view_of_an_interior_light_that_has_not_itself_ceased_to_shine {State : Type}
    (troubled clear : State)
    (lightShines seesWisdom anger : State → Prop)
    (wrath : anger troubled)
    (disturbance : ∀ s, anger s → ¬ seesWisdom s)
    (remains : lightShines troubled)
    (healed : seesWisdom clear)
    (illumination : ∀ s, seesWisdom s → lightShines s) :
    (lightShines troubled ∧ ¬ seesWisdom troubled) ∧ (seesWisdom clear ∧ lightShines clear) ∧ troubled ≠ clear ∧ ¬ (∀ s, ¬ seesWisdom s → ¬ lightShines s) := by
  have hidden := disturbance troubled wrath
  have different : troubled ≠ clear := fun eq => hidden (eq ▸ healed)
  exact ⟨⟨remains,hidden⟩,⟨healed,illumination clear healed⟩,different,fun extinguish => extinguish troubled hidden remains⟩

/-- IV.50. Lombard offers hardly ever, rarely, or never recalling God under overwhelming distress. He likens attention to someone absorbed by a crushing load; his suggested account does not select only the zero-recollection case. SCTA pl-l4d50c2-d1e152. -/
theorem seldom_recollecting_and_never_recollecting_are_distinct_readings_within_the_masters_account_of_absorption_in_suffering {State : Type}
    (rare none : State)
    (recollections : State → Nat)
    (absorbed fitsProposal : State → Prop)
    (limits : recollections rare = 1 ∧ recollections none = 0)
    (occupied : absorbed rare ∧ absorbed none)
    (options : ∀ s, absorbed s → recollections s ≤ 1 → fitsProposal s) :
    (fitsProposal rare ∧ fitsProposal none) ∧ rare ≠ none ∧ ¬ (∀ s, fitsProposal s → recollections s = 0) := by
  have one : recollections rare ≤ 1 := by omega
  have zero : recollections none ≤ 1 := by omega
  have caseRare := options rare occupied.1 one
  have caseNone := options none occupied.2 zero
  have separate : rare ≠ none := by
    intro both
    have counts := congrArg recollections both
    omega
  refine ⟨⟨caseRare,caseNone⟩,separate,?_⟩
  intro onlyNever
  have count := onlyNever rare caseRare
  omega

/-- IV.50. Augustine XX.22 compares two changes, the greater indwelling in the immortal saints and the completion of an event the mortal prophets saw while still future. He interprets going out as reaching something external by knowledge, excluding bodily departure from the blessed abode. SCTA pl-l4d50c7-d1e127. -/
theorem augustines_comparison_of_mortal_prophets_and_immortal_saints_allows_knowledge_of_the_fulfilled_judgment_without_leaving_beatitude {Observer Stage : Type}
    (prophet saint : Observer)
    (promised accomplished : Stage)
    (knows : Observer → Stage → Prop)
    (departs : Observer → Prop)
    (prophecy : knows prophet promised)
    (greaterIndwelling : ∀ t, knows prophet t → knows saint t)
    (manifest : ∀ p, knows p promised → knows p accomplished)
    (abode : ¬ departs saint) :
    (knows saint accomplished ∧ ¬ departs saint) ∧ (knows prophet promised ∧ knows saint promised) ∧ ¬ (∀ p, knows p accomplished → departs p) := by
  have foretold := greaterIndwelling promised prophecy
  have seen := manifest saint foretold
  exact ⟨⟨seen,abode⟩,⟨prophecy,foretold⟩,fun movement => abode (movement saint seen)⟩

/-- IV.50. Gregory’s homily on Lazarus speaks explicitly of the sight of the punishments and then of the power to see whatever happens in creation. Retaining one actual object and universal availability leaves simultaneous actual attention to a second object open. SCTA pl-l4d50c7-d1e118. -/
theorem the_power_to_see_any_created_event_and_the_actual_sight_of_this_judgment_do_not_require_actual_vision_of_every_event {Event : Type}
    (sentence other : Event)
    (available : Event → Prop)
    (capacity : ∀ e, available e)
    (distinct : sentence ≠ other) :
    (∃ attending : Event → Prop, (∀ e, attending e → available e) ∧ attending sentence ∧ ¬ attending other) ∧ (∃ attending : Event → Prop, (∀ e, attending e → available e) ∧ attending sentence ∧ attending other) := by
  constructor
  · exact ⟨fun e => e = sentence,fun e _ => capacity e,rfl,Ne.symm distinct⟩
  · exact ⟨available,fun _ h => h,capacity sentence,capacity other⟩

/-- IV.50. The Latin Isaiah describes a satiation of sight, the Augustinian Latin a spectacle for all flesh, and the Hebrew tradition abhorrence. The Master supplies a further account of the object of gratitude in delivery by grace, closing with Psalm 57:11. Mere observation of a judgment does not entail such praise. SCTA pl-l4d50c7-d1e127, pl-l4d50c7-d1e134. -/
theorem the_elects_thanksgiving_for_their_delivery_adds_an_object_of_praise_to_the_spectacle_described_by_isaiah {Person : Type}
    (saint : Person)
    (recognizes praises recalls blessed afflicted : Person → Prop)
    (recognition : recognizes saint)
    (thanksgiving : ∀ p, recognizes p → praises p)
    (memory : ∀ p, praises p → recalls p)
    (glory : blessed saint)
    (peace : ∀ p, blessed p → ¬ afflicted p) :
    (praises saint ∧ recalls saint ∧ ¬ afflicted saint) ∧ (∃ response : Person → Prop, recognizes saint ∧ ¬ response saint) ∧ (∃ response : Person → Prop, recognizes saint ∧ response saint) := by
  have account := gratitude_for_deliverance_can_accompany_knowledge_of_judgment_without_renewing_the_saints_affliction saint recognizes praises recalls blessed afflicted recognition thanksgiving memory glory peace
  exact ⟨⟨account.1.2,account.2⟩,⟨fun _ => False,recognition,fun h => h⟩,⟨recognizes,recognition,recognition⟩⟩

/-- IV.50. The farewell explicitly says feet of the enthroned one and begins from the face of the same seated figure. Rashi reads the individual seraph as covering its own face and feet. Hugh of Saint-Cher expressly distinguishes the rival construals of the possessive. SCTA pl-l4d50c7-d1e149. -/
theorem the_two_readings_of_the_seraphs_wings_agree_on_the_act_of_veiling_but_assign_face_and_feet_to_different_bearers {Reading Part Bearer : Type}
    (master rashi : Reading)
    (face feet : Part)
    (enthroned seraph : Bearer)
    (owner : Reading → Part → Bearer)
    (veils : Reading → Part → Prop)
    (materials : ∀ r, veils r face ∧ veils r feet)
    (mastersReading : owner master face = enthroned ∧ owner master feet = enthroned)
    (otherReading : owner rashi face = seraph ∧ owner rashi feet = seraph)
    (distinct : enthroned ≠ seraph) :
    (veils master face ∧ veils master feet ∧ veils rashi face ∧ veils rashi feet) ∧ (owner master face ≠ owner rashi face ∧ owner master feet ≠ owner rashi feet) ∧ ¬ (∀ r t, (veils r feet ∧ veils t feet) → owner r feet = owner t feet) := by
  have first : owner master face ≠ owner rashi face := fun h =>
    distinct (mastersReading.1.symm.trans (h.trans otherReading.1))
  have last : owner master feet ≠ owner rashi feet := fun h =>
    distinct (mastersReading.2.symm.trans (h.trans otherReading.2))
  exact ⟨⟨(materials master).1,(materials master).2,materials rashi⟩,⟨first,last⟩,fun same => last (same master rashi ⟨(materials master).2,(materials rashi).2⟩)⟩

/-- IV.50. Aquinas reads the face as the divine beginning, the middle as the created and restorative history, and the feet as final things. His explicit distribution places part of the fourth book in the middle and its final part at the feet. God is treated as the source at the opening and as object of beatific vision at the end. SCTA pl-l4d50c7-d1e149. -/
theorem the_sacramental_and_final_passages_within_book_four_require_distinct_positions_in_aquinass_reading_of_the_masters_route {Passage Book Position Object : Type}
    (firstPassage sacraments resurrection vision : Passage)
    (firstBook fourthBook : Book)
    (face middle feet : Position)
    (deity : Object)
    (volume : Passage → Book)
    (role : Passage → Position)
    (sourceOrEnd : Passage → Object)
    (first : volume firstPassage = firstBook ∧ role firstPassage = face)
    (sacramental : volume sacraments = fourthBook ∧ role sacraments = middle)
    (lastThings : volume resurrection = fourthBook ∧ role resurrection = feet)
    (finalVision : volume vision = fourthBook ∧ role vision = feet)
    (orderRoles : middle ≠ feet)
    (source : sourceOrEnd firstPassage = deity)
    (endObject : sourceOrEnd vision = deity) :
    (sourceOrEnd firstPassage = sourceOrEnd vision ∧ role firstPassage = face ∧ role vision = feet) ∧ (volume sacraments = volume resurrection ∧ role sacraments ≠ role resurrection) ∧ ¬ (∃ bookRole : Book → Position, ∀ p, bookRole (volume p) = role p) := by
  have sameBook := sacramental.1.trans lastThings.1.symm
  have different : role sacraments ≠ role resurrection := fun h =>
    orderRoles (sacramental.2.symm.trans (h.trans lastThings.2))
  refine ⟨⟨source.trans endObject.symm,first.2,finalVision.2⟩,⟨sameBook,different⟩,?_⟩
  rintro ⟨bookRole,assign⟩
  exact different ((assign sacraments).symm.trans ((congrArg bookRole sameBook).trans (assign resurrection)))

/-- IV.50. Aquinas construes the veiling as an absence of complete revelation of the divine and final mysteries. That interpretation permits the communication of some truths about either. The Master declares sufficiency for the writer and qualifies its possible sufficiency for a hearer. SCTA pl-l4d50c7-d1e149. -/
theorem the_partial_revelation_of_the_first_and_last_mysteries_allows_the_writer_to_speak_of_both_without_claiming_full_knowledge {Topic Truth : Type}
    (eternal final : Topic)
    (disclosed allAbout : Topic → Prop)
    (openingTruth finalTruth : Truth)
    (states : Truth → Prop)
    (concerns : Truth → Topic → Prop)
    (beginning : states openingTruth ∧ concerns openingTruth eternal)
    (ending : states finalTruth ∧ concerns finalTruth final)
    (teaching : ∀ q t, states q → concerns q t → disclosed t)
    (veiled : ¬ allAbout eternal ∧ ¬ allAbout final) :
    (disclosed eternal ∧ ¬ allAbout eternal) ∧ (disclosed final ∧ ¬ allAbout final) ∧ ¬ (∀ t, disclosed t → allAbout t) := by
  have atStart := teaching openingTruth eternal beginning.1 beginning.2
  have atEnd := teaching finalTruth final ending.1 ending.2
  exact ⟨⟨atStart,veiled.1⟩,⟨atEnd,veiled.2⟩,fun all => veiled.1 (all eternal atStart)⟩

/-- IV.49. Augustine XIII.4.7 tests the proposal that people know what happiness is and differ only about where to find it. If pleasure and virtue give opposed verdicts upon a life, two exhaustive rival tests cannot both be correct. The Master asks the question and passes over this intervening test. SCTA pl-l4d49c1-d1e152. -/
theorem the_dispute_about_where_happiness_lies_can_be_a_dispute_concerning_which_life_is_happy {Person Life Account : Type}
    (first second : Person)
    (life : Life)
    (identifies : Person → Account)
    (wants knows : Person → Prop)
    (qualifies : Account → Life → Prop)
    (happy : Life → Prop)
    (universal : ∀ p, wants p)
    (acquaintance : ∀ p, wants p → knows p)
    (opposed : qualifies (identifies first) life)
    (other : ¬ qualifies (identifies second) life) :
    (∀ p, knows p) ∧ identifies first ≠ identifies second ∧ ¬ ((∀ l, qualifies (identifies first) l ↔ happy l) ∧ (∀ l, qualifies (identifies second) l ↔ happy l)) := by
  have disagree : identifies first ≠ identifies second := fun same => other (same ▸ opposed)
  have common := universal_love_of_happiness_entails_acquaintance_with_its_description_even_where_its_location_is_disputed first second wants knows identifies universal acquaintance disagree
  refine ⟨common.1,disagree,?_⟩
  intro tests
  exact other ((tests.2 life).2 ((tests.1 life).1 opposed))

/-- IV.49. Cicero’s universal desire for happiness and the observed refusal to live virtuously appear inconsistent if identical realizations may always be substituted in reports of desire. Aquinas later gives the explicit qualification by different considerations of the same reality. SCTA pl-l4d49c1-d1e164. -/
theorem a_general_desire_for_happiness_can_coexist_with_refusal_of_the_same_end_under_the_description_of_a_virtuous_life {Person Description End : Type}
    (refuser : Person)
    (happiness virtue : Description)
    (realizes : Description → End)
    (wants : Person → Description → Prop)
    (allWant : ∀ p, wants p happiness)
    (exampleRefusal : ¬ wants refuser virtue)
    (supposition : realizes happiness = realizes virtue) :
    (wants refuser happiness ∧ ¬ wants refuser virtue ∧ realizes happiness = realizes virtue) ∧ happiness ≠ virtue ∧ ¬ (∀ p x y, realizes x = realizes y → wants p x → wants p y) := by
  have desire := allWant refuser
  exact ⟨⟨desire,exampleRefusal,supposition⟩,(fun same => exampleRefusal (same ▸ desire)),fun substitute => exampleRefusal (substitute refuser happiness virtue supposition desire)⟩

/-- IV.49. Augustine XIII.5.8 distinguishes the misery of the wrongful will from its aggravation when the person has the power to obtain what was wrongfully desired. The public praise given to the wrongdoer in his Psalm example adds a reason to reject another external measure of flourishing. SCTA pl-l4d49c1-d1e170. -/
theorem a_wrongful_desire_can_make_its_agent_miserable_before_it_is_satisfied_and_worse_off_upon_its_fulfillment {State : Type}
    (checkedState fulfilled : State)
    (attainsWish wronglyWills happy : State → Prop)
    (misery : State → Nat)
    (restraint : ¬ attainsWish checkedState)
    (success : attainsWish fulfilled)
    (firstWrong : wronglyWills checkedState)
    (secondWrong : wronglyWills fulfilled)
    (rectitude : ∀ s, happy s → ¬ wronglyWills s)
    (already : ∀ s, wronglyWills s → 0 < misery s)
    (aggravation : ∀ s t, wronglyWills s → wronglyWills t → ¬ attainsWish s → attainsWish t → misery s < misery t) :
    (0 < misery checkedState ∧ misery checkedState < misery fulfilled ∧ ¬ happy checkedState ∧ ¬ happy fulfilled) ∧ ¬ (∀ s, attainsWish s → happy s) ∧ checkedState ≠ fulfilled := by
  have comparison := aggravation checkedState fulfilled firstWrong secondWrong restraint success
  have threshold := fulfillment_of_a_disordered_desire_does_not_suffice_for_happiness fulfilled attainsWish wronglyWills happy success secondWrong rectitude
  exact ⟨⟨already checkedState firstWrong,comparison,(fun h => rectitude checkedState h firstWrong),(fun h => rectitude fulfilled h secondWrong)⟩,threshold,fun same => restraint (same ▸ success)⟩

/-- IV.49. Augustine XIII.7.10 states that the blessed know that the good enjoyed will continue. A presently enjoyed good can be lost later, excluding knowledge of its permanence. Lombard quotes the certainty clause; Aquinas separately excludes both anxiety over loss and a falsely certain belief. SCTA pl-l4d49c1-d1e182. -/
theorem the_certainty_that_the_good_will_remain_adds_something_to_its_present_enjoyment {State Time : Type}
    (secure passing : State)
    (now later : Time)
    (present : State → Time → Prop)
    (certainForever : State → Prop)
    (current : present secure now ∧ present passing now)
    (confidence : certainForever secure)
    (factive : ∀ s, certainForever s → ∀ t, present s t)
    (loss : ¬ present passing later) :
    (present secure later ∧ ¬ certainForever passing ∧ now ≠ later) ∧ ¬ (∀ s, present s now → certainForever s) ∧ ¬ (∀ s r, present s now → present r now → (certainForever s ↔ certainForever r)) := by
  have stable := factive secure confidence later
  have uncertain : ¬ certainForever passing := fun cert => loss (factive passing cert later)
  exact ⟨⟨stable,uncertain,fun same => loss (same ▸ current.2)⟩,(fun all => uncertain (all passing current.2)),fun all => uncertain ((all secure passing current.1 current.2).1 confidence)⟩

/-- IV.49. The final lines splice Augustine XIII.7.10 with XIII.20.25. The latter sets the universal desire seen in each person’s own heart beside the nonuniversal possession of the faith by which happiness is reached. SCTA pl-l4d49c1-d1e182. -/
theorem recognition_of_ones_own_desire_for_happiness_does_not_establish_possession_of_the_faith_by_which_it_is_reached {Person : Type}
    (believer other : Person)
    (desires recognizes faith reaches : Person → Prop)
    (nature : ∀ p, desires p)
    (firstPerson : ∀ p, desires p → recognizes p)
    (faithful : faith believer)
    (without : ¬ faith other)
    (path : ∀ p, reaches p → faith p) :
    (desires believer ∧ recognizes believer ∧ desires other ∧ recognizes other) ∧ believer ≠ other ∧ ¬ reaches other ∧ ¬ (∀ p, recognizes p → faith p) ∧ ¬ (∀ p, desires p → reaches p) := by
  have otherWants := nature other
  have noArrival : ¬ reaches other := fun arrived => without (path other arrived)
  exact ⟨⟨nature believer,firstPerson believer (nature believer),otherWants,firstPerson other otherWants⟩,(fun same => without (same ▸ faithful)),noArrival,(fun all => without (all other (firstPerson other otherWants))),fun all => noArrival (all other otherWants)⟩

end Lombard
