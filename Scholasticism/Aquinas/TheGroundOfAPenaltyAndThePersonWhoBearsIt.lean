import Scholasticism.Aquinas.MoralVoluntary
import Scholasticism.Aquinas.TheGeneralityOfCivilRulesPublicCapacityAndTheActsOfVirtue
import Scholasticism.Aquinas.EzekielAndAugustineOnAnothersFault

namespace Aquinas.TheGroundOfAPenaltyAndThePersonWhoBearsIt

/-- I-II.87.1, co.. The three orders distinguish sources of liability when a deed offends those orders. Aquinas’s later account of the limited reach of civil law supplies a vice that a civil tribunal leaves unpunished. -/
theorem the_three_orders_of_accountability_do_not_require_every_fault_to_receive_a_civil_penalty
    {A : Type}
    (publicDeed privateDeed : A)
    (divineJudgment vice civilPenalty : A → Prop)
    (publicCase : civilPenalty publicDeed ∧ vice publicDeed)
    (other : divineJudgment privateDeed ∧ ¬ civilPenalty privateDeed)
    (moralOrder : ∀ a, divineJudgment a → vice a) :
    (∃ a, civilPenalty a ∧ vice a) ∧ ¬ (∀ a, vice a → civilPenalty a) := by
  have w := Aquinas.TheGeneralityOfCivilRulesPublicCapacityAndTheActsOfVirtue.a_deed_that_providence_judges_while_civil_law_leaves_it_unpunished_exhibits_a_vice_beyond_civil_prohibition privateDeed divineJudgment vice civilPenalty other moralOrder
  obtain ⟨x,v,n⟩ := w
  exact ⟨⟨_,publicCase⟩,fun h => n (h x v)⟩

/-- I-II.87.2, co.. The third, effect-based sense in the answer is illustrated in Aquinas’s lecture on Romans 1:24 by remorse and infamy. He distinguishes these consequences from burdens present in the act and from a restraint withdrawn beforehand. -/
theorem remorse_or_loss_of_reputation_can_follow_a_chosen_wrong_without_being_the_object_the_agent_chose
    {A E : Type}
    (act : A)
    (remorse dishonor : E)
    (chosen : A → Prop)
    (follows sought unwanted : A → E → Prop)
    (will : chosen act)
    (effects : follows act remorse ∧ follows act dishonor)
    (refusal : unwanted act remorse ∧ unwanted act dishonor)
    (intention : ∀ a e, unwanted a e → ¬ sought a e) :
    (chosen act ∧ follows act remorse ∧ ¬ sought act remorse) ∧ (follows act dishonor ∧ ¬ sought act dishonor) ∧ ¬ (∀ a e, chosen a → follows a e → sought a e) := by
  have r := intention _ _ refusal.1
  have d := intention _ _ refusal.2
  exact ⟨⟨will,effects.1,r⟩,⟨effects.2,d⟩,fun h => r (h _ _ will effects.1)⟩

/-- I-II.87.3, co.. Aquinas distinguishes obstacles that nature or an art can remove from loss of the principle of sight itself. The inability to restore a principle by that principle leaves divine restoration open in the model. -/
theorem an_obstruction_of_sight_and_the_loss_of_the_visual_principle_differ_in_the_kind_of_repair_the_analogy_allows
    {E : Type}
    (obstructed destroyed : E)
    (principlePresent obstruction internalRepair divinelyReparable : E → Prop)
    (cases : principlePresent obstructed ∧ obstruction obstructed)
    (help : ∀ e, principlePresent e → obstruction e → internalRepair e)
    (loss : ¬ principlePresent destroyed)
    (need : ∀ e, internalRepair e → principlePresent e)
    (externalPower : divinelyReparable destroyed) :
    (internalRepair obstructed ∧ principlePresent obstructed) ∧ (¬ internalRepair destroyed ∧ divinelyReparable destroyed) ∧ obstructed ≠ destroyed := by
  have i := help _ cases.1 cases.2
  exact ⟨⟨i,cases.1⟩,⟨fun h => loss (need _ h),externalPower⟩,fun e => loss (e ▸ cases.1)⟩

/-- I-II.87.4, co.. The answer identifies two finite things, the changeable object sought and the creature’s act of turning. Neither premise changes the separate judgment about loss of the infinite good. -/
theorem the_finitude_of_the_created_end_and_of_the_creatures_actual_turning_are_two_premises_of_the_measure_of_positive_pain
    {A O : Type}
    (act : A)
    (objectOf : A → O)
    (finiteGood : O → Prop)
    (finiteTurn finitePositive lostInfinite : A → Prop)
    (objectBound : finiteGood (objectOf act))
    (actionBound : finiteTurn act)
    (measure : ∀ a, finiteGood (objectOf a) → finiteTurn a → finitePositive a)
    (loss : lostInfinite act) :
    (finiteGood (objectOf act) ∧ finiteTurn act ∧ finitePositive act) ∧ lostInfinite act := ⟨⟨objectBound,actionBound,measure _ objectBound actionBound⟩,loss⟩

/-- I-II.87.6, co.. Aquinas refers back to his distinction of choice under particular circumstances. The penitent may assume the recompense or patiently accept the imposed burden for that purpose while disliking the burden considered by itself. -/
theorem a_burden_accepted_to_restore_justice_can_be_voluntary_in_the_circumstances_and_unwanted_considered_in_itself
    {S A : Type}
    (reparation abstracted : S)
    (burden : A)
    (chooses refuses : S → A → Prop)
    (restoresJustice satisfactory : A → Prop)
    (acceptance : chooses reparation burden)
    (unwelcome : refuses abstracted burden)
    (opposition : ∀ s a, refuses s a → ¬ chooses s a)
    (purpose : restoresJustice burden)
    (satisfaction : ∀ a, chooses reparation a → restoresJustice a → satisfactory a) :
    (chooses reparation burden ∧ ¬ chooses abstracted burden ∧ reparation ≠ abstracted) ∧ satisfactory burden := by
  have h := Aquinas.MoralVoluntary.fear_changes_the_circumstances_of_choice chooses refuses reparation abstracted burden acceptance unwelcome opposition
  exact ⟨h,satisfaction _ h.1 purpose⟩

/-- I-II.87.6, s. c.. The Vulgate explains the public consequence by mentioning the enemies given occasion to blaspheme. The NET rendering instead addresses David’s own contempt. Pardon and the announced consequence are common to the two readings, but the public third party is an additional exegetical premise. -/
theorem the_two_wordings_of_nathans_explanation_share_the_pardon_and_subsequent_loss_while_only_one_explicitly_names_the_enemies_reaction
    {R : Type}
    (latin alternate : R)
    (pardoned laterLoss mentionsEnemies namesContempt : R → Prop)
    (shared : pardoned latin ∧ laterLoss latin ∧ pardoned alternate ∧ laterLoss alternate)
    (gloss : mentionsEnemies latin)
    (otherReason : namesContempt alternate ∧ ¬ mentionsEnemies alternate) :
    (pardoned latin ∧ laterLoss latin ∧ mentionsEnemies latin) ∧ (pardoned alternate ∧ laterLoss alternate ∧ namesContempt alternate) ∧ ¬ (∀ r, pardoned r → laterLoss r → mentionsEnemies r) := ⟨⟨shared.1,shared.2.1,gloss⟩,⟨shared.2.2.1,shared.2.2.2,otherReason.1⟩,fun h => otherReason.2 (h _ shared.2.2.1 shared.2.2.2)⟩

/-- I-II.87.7, s. c.. In Retractations I.9.5 Augustine quotes Free Choice III.18.51, conditionally relating just punishment to a fault. The omnipotence and justice of God rule out an unjust domination as the origin of this inherited condition, a second step in the passage. -/
theorem augustines_conditional_about_just_punishment_needs_a_further_premise_to_explain_this_penalty_and_does_not_establish_that_every_imposition_is_just
    {E : Type}
    (inherited other : E)
    (penalty just fromFault imposedByUnjust : E → Prop)
    (caseAtIssue : penalty inherited)
    (firstRule : ∀ e, penalty e → just e → fromFault e)
    (unjustOrigin : ∀ e, penalty e → ¬ just e → imposedByUnjust e)
    (excluded : ¬ imposedByUnjust inherited)
    (alternative : penalty other ∧ ¬ just other) :
    (just inherited ∧ fromFault inherited) ∧ ¬ (∀ e, penalty e → just e) := by
  classical
  have j : just inherited := by
    by_contra absent
    exact excluded (unjustOrigin _ caseAtIssue absent)
  exact ⟨⟨j,firstRule _ caseAtIssue j⟩,fun h => alternative.2 (h _ alternative.1)⟩

/-- I-II.87.7, arg. 1. In John 9 Jesus rejects the causal options proposed by the disciples. Aquinas’s lecture construes the denial as specific to this congenital blindness and allows other actual deeds, in light of Romans 3:23 and 1 John 1:8. -/
theorem the_man_and_his_parents_can_have_committed_actual_faults_without_those_faults_explaining_the_congenital_condition
    {P : Type}
    (child parent : P)
    (blind hasCommitted : P → Prop)
    (faultExplains : P → P → Prop)
    (caseOfJohn : blind child)
    (reply : ¬ faultExplains child child ∧ ¬ faultExplains parent child)
    (lives : hasCommitted child ∧ hasCommitted parent) :
    (hasCommitted child ∧ hasCommitted parent ∧ ¬ (faultExplains child child ∨ faultExplains parent child)) ∧ ¬ (∀ p, blind p → faultExplains p p) := by
  have h := Aquinas.JobAndTheManBornBlind.the_man_born_blind_refutes_the_disciples_disjunction_of_a_personal_offense_and_a_parental_offense_as_the_cause_of_every_such_condition child parent blind faultExplains caseOfJohn reply
  exact ⟨⟨lives.1,lives.2,h.2.1⟩,h.2.2⟩

/-- I-II.87.7, ad 1. Aquinas’s lecture distinguishes a consequence from his preferred final-causal interpretation of John 9:3. On the latter, manifestation leads to knowledge of God, itself counted as a good. -/
theorem the_manifestation_of_divine_works_after_healing_and_its_being_the_purpose_of_that_healing_are_distinct_readings_of_john
    {C : Type}
    (purposeOnly consequenceOnly : C)
    (manifests intended knowledge good : C → Prop)
    (resultInBoth : manifests purposeOnly ∧ manifests consequenceOnly)
    (purpose : intended purposeOnly ∧ ¬ intended consequenceOnly)
    (testimony : ∀ c, manifests c → knowledge c)
    (endGood : ∀ c, knowledge c → good c) :
    (good purposeOnly ∧ intended purposeOnly) ∧ (good consequenceOnly ∧ ¬ intended consequenceOnly) ∧ ¬ (∀ c, manifests c → intended c) := by
  have f := fun c h => endGood c (testimony c h)
  exact ⟨⟨f _ resultInBoth.1,purpose.1⟩,⟨f _ resultInBoth.2,purpose.2⟩,fun h => purpose.2 (h _ resultInBoth.2)⟩

/-- I-II.87.8, co.. Augustine asks Auxilius whether the household decree would bar even a subsequently born infant from baptism. Kinship and later membership cannot make the child an agent of the antecedent offense. -/
theorem an_ancestor_and_a_child_born_during_a_household_sanction_can_share_its_outward_scope_without_sharing_responsibility_for_the_fathers_earlier_act
    {P : Type}
    (father subsequentChild : P)
    (household subjectToDecree participated personallyGuilty : P → Prop)
    (family : household father ∧ household subsequentChild)
    (wholeHouse : ∀ p, household p → subjectToDecree p)
    (beforeBirth : ¬ participated subsequentChild)
    (imputation : ∀ p, personallyGuilty p → participated p)
    (parentAct : personallyGuilty father) :
    (subjectToDecree father ∧ personallyGuilty father) ∧ (subjectToDecree subsequentChild ∧ ¬ personallyGuilty subsequentChild) ∧ ¬ (∀ p, subjectToDecree p → personallyGuilty p) := by
  have burden := wholeHouse _ family.2
  have n := fun h => beforeBirth (imputation _ h)
  exact ⟨⟨wholeHouse _ family.1,parentAct⟩,⟨burden,n⟩,fun h => n (h _ burden)⟩

/-- I-II.87.3, ad 2. The Latin Psalter appeals to a sign given to those who fear. In the Magna the sign may be present tribulation, the cross, or Scripture. The warning can act now under the first interpretation while the judgment in question remains future. -/
theorem a_sign_of_future_judgment_can_warn_the_observer_now_before_the_judgment_it_signifies
    {T S : Type}
    (now future : T)
    (sign : S)
    (atTime : S → T → Prop)
    (futureJudgment : T → Prop)
    (warns : S → T → Prop)
    (present : atTime sign now)
    (later : futureJudgment future)
    (notYet : ¬ futureJudgment now)
    (signification : ∀ s t, atTime s t → warns s t) :
    (warns sign now ∧ ¬ futureJudgment now) ∧ (futureJudgment future ∧ now ≠ future) ∧ ¬ (∀ s t, warns s t → futureJudgment t) := by
  have w := signification _ _ present
  exact ⟨⟨w,notYet⟩,⟨later,fun eq => notYet (eq ▸ later)⟩,fun h => notYet (h _ _ w)⟩

end Aquinas.TheGroundOfAPenaltyAndThePersonWhoBearsIt
