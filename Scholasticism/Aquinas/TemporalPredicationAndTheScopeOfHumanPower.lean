import Scholasticism.Lombard.FullnessAndScopeOfWisdomArguments
import Scholasticism.Aquinas.ActivePowerInChrist

namespace Aquinas.TemporalPredicationAndTheScopeOfHumanPower

/-- III.13.1, arg. 1. The quotation supplies reception of power by the man. The objection makes the soul the principal human part and assigns the power there. The transfer to a constituent of the recipient is an added step. -/
theorem a_temporal_reception_ascribed_to_the_man_reaches_the_soul_only_under_a_transfer_to_his_chief_part
    {S : Type}
    (man soul : S)
    (receivesPower : S → Prop)
    (chiefPart : S → S → Prop)
    (saying : receivesPower man)
    (anthropology : chiefPart soul man)
    (transfer : ∀ p s, chiefPart p s → receivesPower s → receivesPower p) :
    receivesPower soul := transfer soul man anthropology saying

/-- III.13.1, ad 1. The answer appeals to the identity of the divine and human person. Lombard’s temporal distinction supplies the personal predication. Naming the one bearer gives the same power under both descriptions. -/
theorem temporal_attribution_to_the_man_requires_neither_a_second_omnipotence_nor_a_new_power_of_the_person
    {T P W : Type}
    (early late : T)
    (man word : P)
    (powerOf : P → W)
    (omnipotent human : T → Prop)
    (eternal : ∀ t, omnipotent t)
    (before : ¬ human early)
    (union : human late)
    (identity : man = word) :
    (human late ∧ omnipotent late) ∧ ¬ (¬ omnipotent early ∧ omnipotent late) ∧ powerOf man = powerOf word := by
  have stages := Lombard.a_newly_true_human_description_of_the_omnipotent_person_does_not_require_new_possession_of_omnipotence early late omnipotent human eternal before union
  exact ⟨stages.1.2,stages.2,congrArg powerOf identity⟩

/-- III.13.1, arg. 2. The objection invokes unlimited divine knowledge and power. The soul’s equality is qualified even on the knowledge side, and moving to power requires a bridge for each possible effect. -/
theorem matching_the_scope_of_divine_vision_confers_omnipotence_only_on_a_transfer_from_known_object_to_producible_effect
    {E : Type}
    (possible known producible : E → Prop)
    (scope : ∀ e, possible e → known e)
    (analogy : ∀ e, known e → producible e) :
    ∀ e, possible e → producible e := fun e h => analogy e (scope e h)

/-- III.13.1, arg. 3. The objection moves from possessing both kinds of knowledge to each object being known practically. It also takes practical knowledge to include the power of making. -/
theorem speculative_knowledge_of_every_item_would_yield_its_production_if_the_practical_and_speculative_ranges_coincided
    {E : Type}
    (speculative practical canMake : E → Prop)
    (knowledge : ∀ e, speculative e)
    (transfer : ∀ e, speculative e → practical e)
    (productive : ∀ e, practical e → canMake e) :
    ∀ e, canMake e := fun e => productive e (transfer e (knowledge e))

/-- III.13.1, s. c.. Exodus 15 supplies the divine name. The restriction of omnipotence to divinity and the enduring createdness of Christ’s soul provide the remaining premises. -/
theorem the_exodus_name_excludes_native_omnipotence_from_a_soul_that_remains_created
    {A : Type}
    (god soul : A)
    (bearsName omnipotent created : A → Prop)
    (exodus : bearsName god)
    (divineName : ∀ a, bearsName a → omnipotent a)
    (reserved : ∀ a, omnipotent a → ¬ created a)
    (creature : created soul) :
    omnipotent god ∧ ¬ omnipotent soul := ⟨divineName god exodus,fun h => reserved soul h creature⟩

/-- III.13.2, arg. 1. Matthew attributes all authority to the risen speaker and Genesis gives heaven and earth as a comprehensive expression. The objector takes authority over each creature as ability of the soul to produce every change in it. -/
theorem all_authority_in_heaven_and_earth_implies_power_in_the_soul_over_every_change_only_on_two_interpretive_transfers
    {C E : Type}
    (inCreation underAuthority : C → Prop)
    (changeOf : E → C)
    (soulCan : E → Prop)
    (genesis : ∀ c, inCreation c)
    (matthew : ∀ c, inCreation c → underAuthority c)
    (reading : ∀ e, underAuthority (changeOf e) → soulCan e) :
    ∀ e, soulCan e := fun e => reading e (matthew _ (genesis _))

/-- III.13.2, ad 1. Remigius explains the timing of the declaration after the resurrection by manifestation. The personal union gives the separate ground for predicating power of the man. -/
theorem a_power_known_to_angels_earlier_and_to_people_later_need_not_first_be_given_when_it_is_publicly_announced
    {T : Type}
    (before after : T)
    (possessed angelsKnow peopleKnow : T → Prop)
    (union : possessed before)
    (previously : angelsKnow before)
    (manifested : peopleKnow after)
    (abiding : possessed before → possessed after) :
    (angelsKnow before ∧ peopleKnow after ∧ possessed after) ∧ ¬ (¬ possessed before ∧ possessed after) := ⟨⟨previously,manifested,abiding union⟩,fun h => h.1 union⟩

/-- III.13.2, arg. 2. The cited hierarchy speaks of one creature moving another, and Dionysius adds illumination of angels. Every change being attainable by some created cause is a stronger quantifier claim. -/
theorem ranking_the_soul_above_every_created_mover_reaches_universal_change_only_if_some_created_mover_can_make_each_change
    {A E : Type}
    (soul : A)
    (created : A → Prop)
    (can : A → E → Prop)
    (coverage : ∀ e, ∃ a, created a ∧ can a e)
    (superior : ∀ a e, created a → can a e → can soul e) :
    ∀ e, can soul e := fun e => (coverage e).elim fun a h => superior a e h.1 h.2

/-- III.13.2, arg. 3. The celestial exception in the letter to Polycarp is used to extend the range of miracles. One extraordinary change gives no universal extension without a separate classification. -/
theorem the_full_gift_of_miracles_implies_power_over_every_change_if_the_miraculous_range_is_unrestricted
    {E : Type}
    (celestial : E)
    (miracle soulCan : E → Prop)
    (instanceOfMiracle : miracle celestial)
    (generalization : miracle celestial → ∀ e, miracle e)
    (gift : ∀ e, miracle e → soulCan e) :
    ∀ e, soulCan e := fun e => gift e (generalization instanceOfMiracle e)

/-- III.13.2, ad 3. Matthew 10 gives the conferral upon the disciples. The gift allows an effect through divine power and does not require native sufficiency in the recipient. -/
theorem communicating_the_gift_to_the_twelve_does_not_make_an_instrument_the_principal_source_of_miracles
    {A : Type}
    (christ disciple : A)
    (gives : A → A → Prop)
    (worksByGod nativeSource : A → Prop)
    (matthew : gives christ disciple)
    (ministry : ∀ p, gives christ p → worksByGod p)
    (instrumental : ∀ p, worksByGod p → ¬ nativeSource p) :
    (gives christ disciple ∧ worksByGod disciple) ∧ ¬ nativeSource disciple := ⟨⟨matthew,ministry disciple matthew⟩,instrumental disciple (ministry disciple matthew)⟩

/-- III.13.2, s. c.. Hebrews 1 assigns universal sustenance to the divine word. The counterargument links fully unrestricted change to universal conservation in existence. -/
theorem the_argument_from_hebrews_reserves_unlimited_transmutation_to_the_one_who_sustains_all_things
    {A : Type}
    (god soul : A)
    (sustains changesAll : A → Prop)
    (hebrews : sustains god)
    (exclusive : ∀ x, sustains x → x = god)
    (scope : ∀ x, changesAll x → sustains x)
    (creature : soul ≠ god) :
    sustains god ∧ ¬ changesAll soul := ⟨hebrews,fun h => creature (exclusive soul (scope soul h))⟩

/-- III.13.3, arg. 1. Damascene calls Christ’s hunger, thirst, fear and death voluntary. Extending what was willed in undergoing them to unrestricted choice over every disposition requires an additional rule. -/
theorem all_actual_sufferings_being_voluntary_entails_mastery_of_every_possible_bodily_state_only_under_a_scope_extension
    {D : Type}
    (actual willed possible achievable : D → Prop)
    (damascene : ∀ d, actual d → willed d)
    (transfer : (∀ d, actual d → willed d) → ∀ d, possible d → achievable d) :
    ∀ d, possible d → achievable d := transfer damascene

/-- III.13.3, ad 1. The reply reads the disputed voluntary character through Damascene’s account of divine permission. Permitting a natural bodily act is distinguishable from originating it by human command. -/
theorem the_divine_will_can_permit_the_flesh_to_undergo_its_own_passions_without_making_each_an_act_of_human_command
    {E : Type}
    (hunger : E)
    (natural permitted undergone humanCommand : E → Prop)
    (flesh : natural hunger)
    (divine : permitted hunger)
    (passions : ∀ e, natural e → permitted e → undergone e)
    (naturalOrder : ¬ humanCommand hunger) :
    (undergone hunger ∧ permitted hunger) ∧ ¬ (∀ e, undergone e → humanCommand e) := by
  have h := passions hunger flesh divine
  exact ⟨⟨h,divine⟩,fun all => naturalOrder (all hunger h)⟩

/-- III.13.3, arg. 2. The objection compares Christ with Adam in original justice. The transition from subjection without injury to unrestricted transformation of the body supplies an additional premise. -/
theorem the_comparison_with_adam_gives_omnipotence_only_if_protection_from_harm_means_command_of_all_transformations
    {P : Type}
    (adam christ : P)
    (safeguarded controlsAll : P → Prop)
    (innocence : safeguarded adam)
    (excellence : safeguarded adam → safeguarded christ)
    (interpretation : ∀ p, safeguarded p → controlsAll p) :
    controlsAll christ := interpretation christ (excellence innocence)

/-- III.13.3, arg. 3. The objection generalizes the bodily effects of a strong imagination to all bodily dispositions under the highest imaginable strength. -/
theorem greater_imaginative_strength_entails_universal_bodily_effects_only_if_no_kind_of_effect_remains_outside_its_reach
    {D : Type}
    (susceptible alterable : D → Prop)
    (perfectImagination : Prop)
    (faculty : perfectImagination)
    (universalScope : perfectImagination → ∀ d, susceptible d)
    (responds : ∀ d, susceptible d → alterable d) :
    ∀ d, alterable d := fun d => responds d (universalScope faculty d)

/-- III.13.3, ad 3. The reply distinguishes dispositions naturally related to imagination, such as local motion, from a limb’s shape. An effect outside that relation limits even a strong imagination. -/
theorem an_imagined_movement_can_affect_the_body_without_the_shape_of_a_hand_being_subject_to_the_same_faculty
    {D : Type}
    (movement handShape : D)
    (related alteredByImage : D → Prop)
    (motion : related movement ∧ alteredByImage movement)
    (anatomy : ¬ related handShape)
    (order : ∀ d, alteredByImage d → related d) :
    (alteredByImage movement ∧ ¬ alteredByImage handShape) ∧ movement ≠ handShape := ⟨⟨motion.2,fun h => anatomy (order handShape h)⟩,fun e => anatomy (e ▸ motion.1)⟩

/-- III.13.3, s. c.. Hebrews 2 gives likeness to the brethren. Nutrition and growth are selected as bodily operations that do not answer simply to rational command. -/
theorem natural_growth_beyond_the_command_of_reason_exhibits_a_limit_of_native_control_in_a_true_human_body
    {E : Type}
    (growth : E)
    (natural subjectToCommand : E → Prop)
    (sharesHumanCondition : Prop)
    (hebrews : sharesHumanCondition)
    (humanGrowth : natural growth)
    (anthropology : sharesHumanCondition → ∀ e, natural e → ¬ subjectToCommand e) :
    ∃ e, natural e ∧ ¬ subjectToCommand e := ⟨growth,humanGrowth,anthropology hebrews growth humanGrowth⟩

/-- III.13.4, arg. 1. Mark 7 joins entering a house, the desire to be unknown and the failure to remain hidden. The objection assigns the failed outcome to a purpose to be accomplished by Christ himself. -/
theorem reading_marks_failure_to_remain_hidden_as_a_frustrated_personal_purpose_yields_a_counterexample_to_unrestricted_execution
    {E : Type}
    (secrecy : E)
    (intends accomplished : E → Prop)
    (purpose : intends secrecy)
    (mark : ¬ accomplished secrecy) :
    ¬ (∀ e, intends e → accomplished e) := fun all => mark (all secrecy purpose)

/-- III.13.4, ad 1. In the Questions transmitted as Augustine, the borderlands distinguish receiving those who come freely from publicly sending disciples to preach there. Aquinas then reports a further reading concerning what others do and the human will. -/
theorem the_gentile_womans_approach_can_be_welcomed_while_a_prior_mission_of_public_proclamation_is_withheld
    {E : Type}
    (preaching approach : E)
    (willed occurs : E → Prop)
    (withheld : ¬ willed preaching)
    (voluntary : willed approach)
    (event : occurs approach)
    (localScope : ¬ occurs preaching) :
    (willed approach ∧ occurs approach) ∧ (¬ willed preaching ∧ ¬ occurs preaching) ∧ preaching ≠ approach := ⟨⟨voluntary,event⟩,⟨withheld,localScope⟩,fun e => withheld (e ▸ voluntary)⟩

/-- III.13.4, arg. 2. Matthew 9 reports the command to the healed men and their contrary publicity. The objector infers the failure of an end intended without qualification. -/
theorem a_request_for_silence_violated_by_its_addressees_is_a_frustrated_absolutely_willed_end_only_if_every_command_has_that_force
    {E : Type}
    (silence : E)
    (commanded absolutelyWilled fulfilled : E → Prop)
    (matthew : commanded silence ∧ ¬ fulfilled silence)
    (sign : ∀ e, commanded e → absolutelyWilled e) :
    ∃ e, absolutelyWilled e ∧ ¬ fulfilled e := ⟨silence,sign silence matthew.1,matthew.2⟩

/-- III.13.4, ad 2. Gregory treats the command as teaching Christ’s servants to avoid self-glory. The benefit of disclosure to others supplies a distinct object for the will. -/
theorem refusing_human_glory_can_be_exemplified_even_when_disclosure_of_the_work_benefits_others
    {E : Type}
    (glory goodOfHearers : E)
    (refused willed : E → Prop)
    (john : refused glory)
    (benefit : willed goodOfHearers)
    (opposite : ∀ e, refused e → ¬ willed e) :
    (refused glory ∧ willed goodOfHearers) ∧ glory ≠ goodOfHearers := ⟨⟨john,benefit⟩,fun e => opposite glory john (e ▸ benefit)⟩

/-- III.13.4, arg. 3. The objector reads Christ’s prayer in Luke 6 through a maxim about asking another for what one cannot do. It needs the same intended act to be under consideration. -/
theorem a_prayer_for_action_entails_inability_to_act_only_if_all_petitions_presuppose_such_inability
    {E : Type}
    (deed : E)
    (asks intends canDo : E → Prop)
    (lukeReading : asks deed ∧ intends deed)
    (independence : ∀ e, asks e → ¬ canDo e) :
    ∃ e, intends e ∧ ¬ canDo e := ⟨deed,lukeReading.2,independence deed lukeReading.1⟩

/-- III.13.4, ad 3. Philippians 2 gives dependence upon God in willing and doing. The reply allows prayer for actions of Christ’s human will as well as for effects requiring divine power. -/
theorem a_human_act_depending_on_god_can_be_both_prayed_for_and_performed_by_the_petitioner
    {E : Type}
    (deed : E)
    (humanAct depends prayed performed : E → Prop)
    (human : humanAct deed)
    (dependence : ∀ e, humanAct e → depends e)
    (petition : ∀ e, depends e → prayed e)
    (execution : performed deed) :
    (prayed deed ∧ performed deed) ∧ ¬ (∀ e, prayed e → ¬ performed e) := by
  have h := petition deed (dependence deed human)
  exact ⟨⟨h,execution⟩,fun all => all deed h execution⟩

/-- III.13.4, s. c.. The cited Questions predicate fulfillment and the refusal to will what ought not to be done. Together these yield a constraint on the scope of fulfilled salvific purposes. -/
theorem the_questions_maxim_about_the_saviors_will_excludes_willing_what_is_known_not_to_be_due
    {E : Type}
    (judgedUndue willed fulfilled : E → Prop)
    (wisdom : ∀ e, judgedUndue e → ¬ willed e)
    (accomplishment : ∀ e, willed e → fulfilled e) :
    ∀ e, willed e → fulfilled e ∧ ¬ judgedUndue e := fun e w => ⟨accomplishment e w,fun u => wisdom e u w⟩

end Aquinas.TemporalPredicationAndTheScopeOfHumanPower
