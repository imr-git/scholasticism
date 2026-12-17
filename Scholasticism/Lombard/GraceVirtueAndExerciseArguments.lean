import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
namespace Lombard

/-- II.26.2–4, especially 4 §§2–5. SCTA pl-l2d26c2-d1e116, pl-l2d26c2-d1e120, pl-l2d26c3-d1e108, pl-l2d26c3-d1e118, pl-l2d26c4-d1e118, pl-l2d26c4-d1e124, pl-l2d26c4-d1e132, pl-l2d26c4-d1e135. Requirement of volition for believing does not make a prior wish for faith sufficient for faith. -/
theorem willing_belief_does_not_make_the_unhealed_will_its_sufficient_cause {Stage : Type}
    (preparation : Stage)
    (willing faith : Stage → Prop)
    (consent : ∀ s, faith s → willing s)
    (seeks : willing preparation)
    (awaits : ¬ faith preparation) :
    (∀ s, faith s → willing s) ∧ ¬ (∀ s, willing s → faith s) := by
  exact ⟨consent, fun sufficient => awaits (sufficient preparation seeks)⟩

/-- II.26.5–7. SCTA pl-l2d26c5-d1e108, pl-l2d26c6-d1e108, pl-l2d26c6-d1e111, pl-l2d26c6-d1e116, pl-l2d26c7-d1e108. The Psalmist can recognize and desire to desire a good before taking delight in performing it. -/
theorem desiring_to_desire_the_good_differs_from_already_delighting_in_it {Person : Type}
    (seeker : Person)
    (sees wishesToDelight delights justified : Person → Prop)
    (understands : sees seeker)
    (wish : wishesToDelight seeker)
    (weak : ¬ delights seeker)
    (effective : ∀ p, justified p → delights p) :
    (sees seeker ∧ wishesToDelight seeker) ∧ ¬ justified seeker := by
  exact ⟨⟨understands, wish⟩, fun saved => weak (effective seeker saved)⟩

/-- Brady II.26.8 §§1–2; SCTA II.27.1, pl-l2d27c1-d1e108, pl-l2d27c1-d1e111. One donor’s gift can prepare a will at a stage before action and help at a stage of actual action. -/
theorem one_gift_may_have_distinct_preparatory_and_cooperative_effects {Gift State : Type}
    (gift : Gift)
    (early later : State)
    (prepares assists : Gift → State → Prop)
    (acts : State → Prop)
    (preparesWill : prepares gift early)
    (cooperates : assists gift later)
    (waiting : ¬ acts early)
    (performance : acts later) :
    early ≠ later ∧ (∃ g, prepares g early ∧ assists g later) := by
  exact ⟨fun e => waiting (e ▸ performance), gift, preparesWill, cooperates⟩

/-- Brady II.26.10–11; SCTA II.27.3–4, pl-l2d27c3-d1e105, pl-l2d27c3-d1e110, pl-l2d27c4-d1e108, pl-l2d27c4-d1e111, pl-l2d27c4-d1e114. A power necessary for good use can admit a bad use, unlike the great goods. -/
theorem the_middle_good_of_choice_cannot_be_identified_with_a_virtue_immune_to_misuse {Good : Type}
    (choice virtue : Good)
    (misusable necessaryForRight : Good → Prop)
    (power : necessaryForRight choice)
    (wrong : misusable choice)
    (incorrupt : ¬ misusable virtue) :
    necessaryForRight choice ∧ choice ≠ virtue := by
  exact ⟨power, fun identity => incorrupt (identity ▸ wrong)⟩

/-- II.27.1–2 and 8 §§4–6, on the quality account. SCTA pl-l2d27c5-d1e108, pl-l2d27c5-d1e111, pl-l2d27c5-d1e114, pl-l2d27c6-d1e108, pl-l2d27c6-d1e118, pl-l2d27c12-d1e121, pl-l2d27c12-d1e135, pl-l2d27c12-d1e139. What God alone gives is distinguished from the motion of believing elicited by free judgment. -/
theorem virtue_considered_as_the_principle_of_belief_is_distinct_from_its_exercise {Reality : Type}
    (quality believing : Reality)
    (givenAlone actOfChoice : Reality → Prop)
    (bestowed : givenAlone quality)
    (unearned : ∀ x, givenAlone x → ¬ actOfChoice x)
    (exercise : actOfChoice believing) :
    quality ≠ believing := by
  intro same
  exact unearned quality bestowed (same ▸ exercise)

/-- II.27.3–7. SCTA pl-l2d27c7-d1e108, pl-l2d27c8-d1e108, pl-l2d27c8-d1e114, pl-l2d27c9-d1e108, pl-l2d27c10-d1e108, pl-l2d27c10-d1e111, pl-l2d27c11-d1e108, pl-l2d27c11-d1e111. The same good use can be a gift received from a principal cause and an exercise of the healed will. -/
theorem grace_as_principal_source_and_the_wills_cooperation_do_not_compete_for_the_same_role {Act : Type}
    (believing : Act)
    (graced human merit : Act → Prop)
    (gift : graced believing)
    (exercise : human believing)
    (reward : ∀ a, graced a → human a → merit a) :
    (∃ a, merit a ∧ graced a ∧ human a) ∧ ¬ (∀ a, graced a → ¬ human a) := by
  exact ⟨⟨believing, reward believing gift exercise, gift, exercise⟩, fun exclusive => exclusive believing gift exercise⟩

/-- II.27.8 §§1–7. SCTA pl-l2d27c12-d1e108, pl-l2d27c12-d1e111, pl-l2d27c12-d1e114, pl-l2d27c12-d1e118, pl-l2d27c12-d1e126, pl-l2d27c12-d1e142. The act-reading distinguishes an inward act that is virtue from an outward work. -/
theorem an_interior_and_an_exterior_use_can_receive_different_classifications {Act : Type}
    (assent deed : Act)
    (inward outward virtue workOfVirtue : Act → Prop)
    (will : inward assent)
    (body : outward deed)
    (innerRule : ∀ a, inward a → virtue a)
    (externalRule : ∀ a, outward a → workOfVirtue a ∧ ¬ virtue a) :
    virtue assent ∧ workOfVirtue deed ∧ assent ≠ deed := by
  have internal := innerRule assent will
  have external := externalRule deed body
  exact ⟨internal, external.1, fun same => external.2 (same ▸ internal)⟩

/-- II.26, pl-l2d26c7-d1e111. Lombard attributes the examples of agriculture and house-building to Augustine. They occur in the anonymous Hypomnesticon III.4. -/
theorem acts_good_for_temporal_life_need_not_be_meritorious_acts_of_charity {Act : Type}
    (cultivation : Act)
    (useful meritorious aided : Act → Prop)
    (farming : useful cultivation)
    (beforeAid : ¬ aided cultivation)
    (meritRequires : ∀ x, meritorious x → aided x) :
    ∃ x, useful x ∧ ¬ meritorious x := by
  exact ⟨cultivation, farming, fun h => beforeAid (meritRequires cultivation h)⟩

/-- II.27 c.6 §3, SCTA pl-l2d27c10-d1e116, pl-l2d27c10-d1e120. On the stated opinion the free act receives the name of its producing virtue. -/
theorem naming_an_act_for_the_virtue_that_produces_it_preserves_their_difference {Reality : Type}
    (habit goodUse : Reality)
    (produces : Reality → Reality → Prop)
    (calledVirtue : Reality → Prop)
    (work : produces habit goodUse)
    (priority : ∀ x, ¬ produces x x)
    (properName : calledVirtue habit)
    (denomination : ∀ x y, calledVirtue x → produces x y → calledVirtue y) :
    calledVirtue habit ∧ calledVirtue goodUse ∧ habit ≠ goodUse := by
  refine ⟨properName, denomination habit goodUse properName work, ?_⟩
  intro same
  exact priority goodUse (same ▸ work)

/-- II.27 cc.4–5 and c.8 §4, SCTA pl-l2d27c8-d1e114, pl-l2d27c9-d1e108, pl-l2d27c12-d1e121. Charity moves the will to love in Lombard’s quality account. -/
theorem the_love_elicited_in_a_person_differs_from_its_uncreated_principle {Reality : Type}
    (charity spirit loving : Reality)
    (changes : Reality → Prop)
    (causes : Reality → Reality → Prop)
    (elicitedByWill : Reality → Prop)
    (teaching : charity = spirit)
    (moves : causes charity loving)
    (human : elicitedByWill loving)
    (temporal : ∀ x, elicitedByWill x → changes x)
    (divine : ¬ changes spirit) :
    causes spirit loving ∧ spirit ≠ loving ∧ elicitedByWill loving := by
  have moved : causes spirit loving := teaching ▸ moves
  obtain ⟨produced, distinct⟩ := causing_an_act_does_not_make_the_cause_the_mutable_act spirit loving changes causes moved (temporal loving human) divine
  exact ⟨produced, distinct, human⟩

/-- II.27 c.5, SCTA pl-l2d27c9-d1e108. Faith and hope merit eternal life only through acts formed by charity. -/
theorem a_quality_of_assent_can_remain_where_the_merit_of_life_is_absent {Person Act : Type}
    (believer : Person)
    (assent : Act)
    (elicits : Person → Act → Prop)
    (believes hasCharity : Person → Prop)
    (meritsLife : Act → Prop)
    (faith : believes believer)
    (exercise : elicits believer assent)
    (unformed : ¬ hasCharity believer)
    (condition : ∀ p a, elicits p a → meritsLife a → hasCharity p) :
    believes believer ∧ ¬ meritsLife assent ∧ ¬ (∀ p a, believes p → elicits p a → meritsLife a) := by
  have noMerit : ¬ meritsLife assent := fun h => unformed (condition believer assent exercise h)
  exact ⟨faith, noMerit, fun rule => noMerit (rule believer assent faith exercise)⟩

/-- II.26 c.1. Romans excludes an independent prior merit of willing or running while retaining the willing that grace prepares. SCTA pl-l2d26c1-d1e120. -/
theorem prevenient_mercy_reverses_the_proposed_causal_order_without_excluding_the_human_act_of_willing {Process : Type}
    (mercy willing : Process)
    (causes : Process → Process → Prop)
    (occurs : Process → Prop)
    (priority : causes mercy willing)
    (effective : ∀ a b, occurs a → causes a b → occurs b)
    (given : occurs mercy)
    (asymmetry : ∀ a b, causes a b → ¬ causes b a) :
    occurs willing ∧ ¬ causes willing mercy := by
  exact ⟨effective mercy willing given priority, asymmetry mercy willing priority⟩

/-- Brady and Magister II.26; SCTA II.27. Brady c.11 §1; SCTA pl-l2d27c4-d1e111. The citation of Augustine assigns the good use itself to God as its giver. -/
theorem every_good_use_of_free_choice_classified_as_virtue_receives_its_goodness_from_god {Good : Type}
    (choice useOfChoice : Good)
    (middle great smallest virtue fromGod : Good → Prop)
    (faculty : middle choice)
    (useIsVirtue : virtue useOfChoice)
    (rank : ∀ x, virtue x → great x)
    (donor : ∀ x, (great x ∨ middle x ∨ smallest x) → fromGod x) :
    fromGod choice ∧ great useOfChoice ∧ fromGod useOfChoice := by
  have greatest := rank useOfChoice useIsVirtue
  exact ⟨donor choice (Or.inr (Or.inl faculty)), greatest, donor useOfChoice (Or.inl greatest)⟩

/-- Brady and Magister II.26; SCTA II.27. Brady c.11 §2; SCTA pl-l2d27c4-d1e114. The difficulty compares two applications of the expression good use to different objects. -/
theorem equating_good_use_both_with_virtue_and_with_its_distinct_work_produces_the_difficulty {Reality : Type}
    (habit useOfChoice operation : Reality)
    (principleDistinct : habit ≠ operation) :
    (useOfChoice = habit → useOfChoice ≠ operation) ∧ (useOfChoice = operation → useOfChoice ≠ habit) := by
  exact ⟨fun h w => principleDistinct (h.symm.trans w), fun w h => principleDistinct (h.symm.trans w)⟩

/-- II.26. Augustine reads not I but grace with me as denying the possibility of the good deed without assistance. SCTA pl-l2d26c1-d1e123. -/
theorem pauls_work_with_grace_excludes_both_his_inactivity_and_his_unaided_sufficiency {Agent : Type}
    (paul : Agent)
    (works aided sufficientAlone : Agent → Prop)
    (activity : works paul)
    (condition : ∀ a, works a → aided a)
    (indispensable : ∀ a, works a → ¬ sufficientAlone a) :
    (works paul ∧ aided paul ∧ ¬ sufficientAlone paul) ∧ ¬ (∀ a, aided a → ¬ works a) := by
  have help := condition paul activity
  exact ⟨⟨activity, help, indispensable paul activity⟩, fun replacement => replacement paul help activity⟩

/-- II.26. Lombard distinguishes earlier goods assisted by grace from those ascribed to free choice alone. Mere temporal precedence makes neither kind merit for the gift that justifies. He also excludes their earning eternal life. SCTA pl-l2d26c7-d1e108. -/
theorem the_two_sorts_of_good_preceding_justification_do_not_supply_a_claim_to_first_grace_or_to_eternal_life {Act : Type}
    (disposition cultivation : Act)
    (prior aided earnsLife earnsFirstGrace : Act → Prop)
    (firstGraceOwed : Prop)
    (preparation : prior disposition ∧ aided disposition)
    (ordinary : prior cultivation ∧ ¬ aided cultivation)
    (undeserved : ¬ firstGraceOwed)
    (desert : ∀ x, earnsFirstGrace x → firstGraceOwed)
    (life : ∀ x, prior x → ¬ earnsLife x) :
    (aided disposition ∧ ¬ earnsFirstGrace disposition ∧ ¬ earnsLife disposition) ∧ (¬ aided cultivation ∧ ¬ earnsFirstGrace cultivation ∧ ¬ earnsLife cultivation) ∧ disposition ≠ cultivation := by
  have noDebt : ∀ x, ¬ earnsFirstGrace x := fun x claim => undeserved (desert x claim)
  exact ⟨⟨preparation.2, noDebt disposition, life disposition preparation.1⟩, ⟨ordinary.2, noDebt cultivation, life cultivation ordinary.1⟩, fun same => ordinary.2 (same ▸ preparation.2)⟩

/-- II.26. Lombard follows the examples given under Augustine’s name. The actual Hypomnesticon expressly puts natural goods under divine government even while distinguishing them from works directed to God requiring further aid. SCTA pl-l2d26c7-d1e111. -/
theorem acting_before_cooperating_grace_leaves_room_for_divine_government_of_the_very_good_one_can_freely_choose {Act : Type}
    (cultivation : Act)
    (temporal meritorious cooperating governed : Act → Prop)
    (farm : temporal cultivation)
    (ordinary : ¬ cooperating cultivation)
    (meritRequires : ∀ x, meritorious x → cooperating x)
    (providence : ∀ x, temporal x → governed x) :
    (∃ x, temporal x ∧ ¬ meritorious x) ∧ (∃ x, temporal x ∧ governed x ∧ ¬ cooperating x) ∧ ¬ (∀ x, ¬ cooperating x → ¬ governed x) := by
  have limited := acts_good_for_temporal_life_need_not_be_meritorious_acts_of_charity cultivation temporal meritorious cooperating farm ordinary meritRequires
  have rule := providence cultivation farm
  exact ⟨limited, ⟨cultivation, farm, rule, ordinary⟩, fun withdraw => withdraw cultivation ordinary rule⟩

/-- II.26. The source of Lombard’s citation distinguishes willing operations good for earthly life from starting and completing works directed to God without divine help. The example does not erase that boundary. SCTA pl-l2d26c7-d1e111. -/
theorem an_ability_to_choose_a_temporal_good_does_not_supply_the_ability_to_begin_or_finish_every_work_directed_to_god {Work : Type}
    (house reconciliation : Work)
    (naturallyWilled directedToGod : Work → Prop)
    (begunWithoutHelp finishedWithoutHelp : Work → Prop)
    (household : naturallyWilled house)
    (spiritual : directedToGod reconciliation)
    (limit : ∀ w, directedToGod w → ¬ begunWithoutHelp w ∧ ¬ finishedWithoutHelp w) :
    (∃ w, naturallyWilled w) ∧ (∃ w, directedToGod w ∧ ¬ begunWithoutHelp w ∧ ¬ finishedWithoutHelp w) ∧ ¬ (∀ w, begunWithoutHelp w) ∧ ¬ (∀ w, finishedWithoutHelp w) := by
  have bound := limit reconciliation spiritual
  exact ⟨⟨house, household⟩, ⟨reconciliation, spiritual, bound⟩, fun all => bound.1 (all reconciliation), fun all => bound.2 (all reconciliation)⟩

/-- II.26. The two formulations share voluntary acquisition. Augustine also gives retention, while Lombard gives refusal of admission and immediately applies it to evil. SCTA pl-l2d26c2-d1e108. -/
theorem retaining_a_good_already_held_and_refusing_to_admit_an_evil_are_different_aims_within_the_two_transmitted_definitions_of_will {Object : Type}
    (good evil sought : Object)
    (alreadyHeld seeksRetention refusesAdmission seeksAcquisition : Object → Prop)
    (kept : seeksRetention good)
    (refused : refusesAdmission evil)
    (outside : ¬ alreadyHeld evil)
    (keeping : ∀ x, seeksRetention x → alreadyHeld x)
    (acquired : seeksAcquisition sought) :
    (seeksAcquisition sought ∧ alreadyHeld good) ∧ (refusesAdmission evil ∧ ¬ seeksRetention evil) ∧ ¬ (∀ x, refusesAdmission x → seeksRetention x) := by
  have present := keeping good kept
  have different : ¬ seeksRetention evil := fun retain => outside (keeping evil retain)
  exact ⟨⟨acquired,present⟩,⟨refused,different⟩,fun exchange => different (exchange evil refused)⟩

/-- II.26. Augustine tests a symmetrical insufficiency reading of Romans 9:16. It licenses the verbal converse, whereas prevenient mercy accounts for willing without depending on its occurrence as a prior cause. SCTA pl-l2d26c2-d1e111. -/
theorem the_symmetry_of_two_required_conditions_does_not_explain_pauls_asymmetry_between_mercy_and_the_will {Process : Type}
    (mercy willing : Process)
    (causes : Process → Process → Prop)
    (occurs : Process → Prop)
    (finishes : Prop)
    (needed : finishes → occurs willing ∧ occurs mercy)
    (prepares : causes mercy willing)
    (effective : ∀ x y, occurs x → causes x y → occurs y)
    (given : occurs mercy)
    (asymmetry : ∀ x y, causes x y → ¬ causes y x) :
    ((finishes → occurs willing ∧ occurs mercy) ↔ (finishes → occurs mercy ∧ occurs willing)) ∧ (occurs willing ∧ ¬ causes willing mercy) ∧ (finishes → occurs mercy) := by
  have actual := prevenient_mercy_reverses_the_proposed_causal_order_without_excluding_the_human_act_of_willing mercy willing causes occurs prepares effective given asymmetry
  constructor
  · exact ⟨fun h f => ⟨(h f).2,(h f).1⟩,fun h f => ⟨(h f).2,(h f).1⟩⟩
  · exact ⟨actual,fun f => (needed f).2⟩

/-- II.26. The letter to Paulinus reconciles being justified by faith with gratuitous justification by applying the Pauline question about what the believer has not received to faith itself. SCTA pl-l2d26c3-d1e111. -/
theorem faith_received_as_a_gift_can_be_the_means_of_justification_without_giving_the_recipient_an_unaided_first_claim {Gift : Type}
    (faith justification : Gift)
    (received possessed firstIndependent : Gift → Prop)
    (secures : Gift → Gift → Prop)
    (believes : possessed faith)
    (measure : ∀ x, possessed x → received x)
    (throughFaith : secures faith justification)
    (own : ∀ x, firstIndependent x → ¬ received x) :
    (∃ g, received g ∧ secures g justification) ∧ ¬ firstIndependent faith ∧ ¬ (∀ g, secures g justification → firstIndependent g) := by
  have given := measure faith believes
  have dependent : ¬ firstIndependent faith := fun prior => own faith prior given
  exact ⟨⟨faith,given,throughFaith⟩,dependent,fun rule => dependent (rule faith throughFaith)⟩

/-- II.26. Augustine keeps the will as the power used in sin and right living but argues that its release from servitude is given before its merit because a payment for prior merit would not be gratuitous. SCTA pl-l2d26c3-d1e114. -/
theorem the_gratuitous_liberation_of_a_will_that_can_sin_and_live_rightly_must_precede_the_merit_of_its_good_willing {Act : Type}
    (fault good : Act)
    (usesWill rightLiving liberated assisted : Act → Prop)
    (precedesMerit paidForPriorMerit gratuitous : Prop)
    (sin : usesWill fault ∧ ¬ rightLiving fault)
    (upright : rightLiving good)
    (byWill : ∀ x, rightLiving x → usesWill x)
    (requiresHealing : ∀ x, rightLiving x → liberated x ∧ assisted x)
    (alternative : ¬ precedesMerit → paidForPriorMerit)
    (gift : gratuitous)
    (debt : paidForPriorMerit → ¬ gratuitous) :
    (usesWill fault ∧ usesWill good ∧ ¬ (∀ x, usesWill x → rightLiving x)) ∧ (liberated good ∧ assisted good) ∧ precedesMerit := by
  have priority : precedesMerit := by
    classical
    exact Classical.byContradiction (fun h => debt (alternative h) gift)
  exact ⟨⟨sin.1,byWill good upright,fun universal => sin.2 (universal fault sin.1)⟩,requiresHealing good upright,priority⟩

/-- II.26. Brady II.26 c.8 §2 (= SCTA II.27 c.1 §2). Some reasonably hold that one grace, one gift, and one virtue prepares the will and then assists its exercise. The conditional reconstructs that account. A different effect or name does not multiply its bearer. SCTA pl-l2d27c1-d1e111. -/
theorem on_the_reported_one_gift_account_the_operating_and_cooperating_names_follow_distinct_effects_of_the_same_virtue {Gift Stage : Type}
    (gift : Gift)
    (early later : Stage)
    (prepares assists : Gift → Stage → Prop)
    (acts : Stage → Prop)
    (grace virtue operating cooperating : Gift → Prop)
    (reported : grace gift ∧ virtue gift ∧ prepares gift early ∧ assists gift later)
    (pending : ¬ acts early)
    (performed : acts later)
    (preparatoryName : ∀ g, prepares g early → operating g)
    (assistingName : ∀ g, assists g later → cooperating g) :
    ((operating gift ∧ cooperating gift) ∧ (grace gift ∧ virtue gift)) ∧ (early ≠ later ∧ (∃ g, prepares g early ∧ assists g later)) ∧ ¬ (∀ g h, operating g → cooperating h → g ≠ h) := by
  have stages := one_gift_may_have_distinct_preparatory_and_cooperative_effects gift early later prepares assists acts reported.2.2.1 reported.2.2.2 pending performed
  have op := preparatoryName gift reported.2.2.1
  have coop := assistingName gift reported.2.2.2
  exact ⟨⟨⟨op,coop⟩,reported.1,reported.2.1⟩,stages,fun multiply => multiply gift gift op coop rfl⟩

/-- II.27. II.27 cc.6–8. The Master attributes the quality account to some, reports a distinct inward-act account and leaves judgment to the reader. Both can call the inward good use virtue. One calls it by its producing quality; the other assigns virtue properly to the interior use. SCTA pl-l2d27c10-d1e116, pl-l2d27c10-d1e120, pl-l2d27c12-d1e108, pl-l2d27c12-d1e121, pl-l2d27c12-d1e142. -/
theorem the_two_schools_can_name_the_inward_good_use_a_virtue_while_disagreeing_whether_it_is_the_virtue_that_produces_it {Reality : Type}
    (gift inward : Reality)
    (produces : Reality → Reality → Prop)
    (namedOnQualityView properOnQualityView properOnActView : Reality → Prop)
    (work : produces gift inward)
    (priority : ∀ x, ¬ produces x x)
    (qualityName : namedOnQualityView gift)
    (denomination : ∀ x y, namedOnQualityView x → produces x y → namedOnQualityView y)
    (principal : properOnQualityView inward → inward = gift)
    (interior : properOnActView inward) :
    (namedOnQualityView inward ∧ properOnActView inward ∧ ¬ properOnQualityView inward) ∧ (gift ≠ inward ∧ ¬ (∀ x, properOnActView x ↔ properOnQualityView x)) := by
  have names := naming_an_act_for_the_virtue_that_produces_it_preserves_their_difference gift inward produces namedOnQualityView work priority qualityName denomination
  have improper : ¬ properOnQualityView inward := fun h => names.2.2 (principal h).symm
  exact ⟨⟨names.2.1,interior,improper⟩,names.2.2,fun agreement => improper ((agreement inward).1 interior)⟩

end Lombard
