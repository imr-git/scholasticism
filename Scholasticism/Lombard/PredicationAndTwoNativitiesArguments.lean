import Scholasticism.Lombard.ThreeIncarnationAccountsArguments
namespace Lombard

/-- III.7.1. A new human predicate does not date the beginning of divinity. SCTA pl-l3d7c1-d1e117, pl-l3d7c1-d1e120, pl-l3d7c1-d1e123, pl-l3d7c2-d1e261, pl-l3d7c3-d1e136. -/
theorem a_new_predicate_of_the_humanity_can_coexist_with_continuous_divinity {Time : Type}
    (early late : Time)
    (divine human : Time → Prop)
    (eternal : ∀ t, divine t)
    (prior : ¬ human early)
    (nowHuman : human late) :
    (divine early ∧ ¬ human early) ∧ (divine late ∧ human late) ∧ early ≠ late := by
  exact ⟨⟨eternal early, prior⟩, ⟨eternal late, nowHuman⟩, fun eq => prior (eq ▸ nowHuman)⟩

/-- III.7.2. Preexistence excludes the ordinary whole-from-parts interpretation of the second school. SCTA pl-l3d7c1-d1e133, pl-l3d7c1-d1e148, pl-l3d7c2-d1e117, pl-l3d7c2-d1e120, pl-l3d7c2-d1e163, pl-l3d7c2-d1e179, pl-l3d7c2-d1e218, pl-l3d7c2-d1e240, pl-l3d7c2-d1e252, pl-l3d7c3-d1e136. -/
theorem the_preexistent_person_is_not_a_new_whole_first_constituted_from_parts {Person : Type}
    (word : Person)
    (subsistsBefore inTwo ordinaryWhole : Person → Prop)
    (prior : subsistsBefore word)
    (union : inTwo word)
    (firstConstituted : ∀ p, ordinaryWhole p → ¬ subsistsBefore p) :
    inTwo word ∧ ¬ ordinaryWhole word := by
  exact ⟨union, fun h => firstConstituted word h prior⟩

/-- III.7.2–3. The predestined human state need not be the origin of the eternal sonship. SCTA pl-l3d7c2-d1e114, pl-l3d7c2-d1e274, pl-l3d7c2-d1e277. -/
theorem predestination_of_a_temporal_human_state_does_not_make_the_eternal_sonship_begin {Time : Type}
    (now : Time)
    (son human : Time → Prop)
    (appointed begins : Prop)
    (eternal : ∀ t, son t)
    (newStatus : begins → ∃ t, ¬ son t)
    (humanState : human now)
    (decree : appointed) :
    (appointed ∧ ¬ begins) ∧ human now ∧ son now := by
  have qualified := appointment_as_man_does_not_begin_divine_sonship son begins appointed eternal newStatus decree
  exact ⟨qualified, humanState, eternal now⟩

/-- III.8.1. Reception of humanity in the shared nature supplies no nature-level generation. SCTA pl-l3d8c1-d1e117, pl-l3d8c1-d1e120, pl-l3d8c1-d1e123, pl-l3d8c1-d1e127. -/
theorem a_nature_united_in_the_son_is_not_thereby_the_eternally_begotten_subject {Nature : Type}
    (paternal filial : Nature)
    (generates : Nature → Nature → Prop)
    (united : Nature → Prop)
    (one : paternal = filial)
    (assumption : united filial)
    (noSelf : ∀ n, ¬ generates n n) :
    united filial ∧ ¬ generates paternal filial := by
  exact ⟨assumption, substituting_the_same_reality_for_its_begetter_would_give_self_generation paternal filial generates one noSelf⟩

/-- III.8.2. Distinct births have a common personal subject. SCTA pl-l3d8c2-d1e117, pl-l3d8c2-d1e120, pl-l3d8c2-d1e123, pl-l3d8c2-d1e139, pl-l3d8c2-d1e148. -/
theorem eternal_and_temporal_nativities_of_one_subject_are_two_births {Birth Person : Type}
    (eternal temporal : Birth)
    (son : Person)
    (subject : Birth → Person)
    (inTime : Birth → Prop)
    (father : subject eternal = son)
    (mother : subject temporal = son)
    (beforeTime : ¬ inTime eternal)
    (inHistory : inTime temporal) :
    eternal ≠ temporal ∧ subject eternal = subject temporal := by
  exact ⟨fun eq => beforeTime (eq ▸ inHistory), father.trans mother.symm⟩

/-- III.7. Apply the earlier distinction between personal union and conversion of natures to different what without a different who. SCTA pl-l3d7c2-d1e127, pl-l3d7c2-d1e139, pl-l3d7c2-d1e148, pl-l3d7c2-d1e154, pl-l3d7c2-d1e163, pl-l3d7c2-d1e166, pl-l3d7c2-d1e179, pl-l3d7c2-d1e209, pl-l3d7c2-d1e218, pl-l3d7c2-d1e224. -/
theorem natural_difference_and_a_single_personal_bearer_reconcile_the_two_formulations {Nature Person : Type}
    (divine human : Nature)
    (word : Person)
    (united : Person → Nature → Nature → Prop)
    (divineBearer humanBearer : Person)
    (union : united word divine human)
    (distinct : divine ≠ human)
    (eternal : divineBearer = word)
    (temporal : humanBearer = word) :
    divineBearer = humanBearer ∧ ¬ (∀ p x y, united p x y → x = y) := by
  have earlier := union_of_natures_in_one_person_does_not_require_conversion_of_either_nature divine human word united union distinct
  exact ⟨eternal.trans temporal.symm, earlier.2⟩

/-- III.8. The objection identifies the object united in the Virgin with the subject born of the Virgin. SCTA pl-l3d8c1-d1e120, pl-l3d8c1-d1e123, pl-l3d8c1-d1e127. -/
theorem being_united_in_the_womb_does_not_assign_every_term_the_filiation_of_the_son {Term : Type}
    (son commonNature : Term)
    (unitedInWomb bornFromFather bornFromMother : Term → Prop)
    (union : unitedInWomb commonNature)
    (notBegotten : ¬ bornFromFather commonNature)
    (oneFiliation : ∀ x, bornFromMother x → bornFromFather x)
    (nativity : bornFromMother son) :
    ¬ (∀ x, unitedInWomb x → bornFromMother x) ∧ son ≠ commonNature := by
  have excluded : ¬ bornFromMother commonNature := fun h => notBegotten (oneFiliation commonNature h)
  exact ⟨fun rule => excluded (rule commonNature union), fun h => excluded (h ▸ nativity)⟩

/-- III.7. Damascene answers exhibition of the two natures by a reductio of fusion. SCTA pl-l3d7c2-d1e166. -/
theorem a_single_new_composite_nature_would_lose_consubstantiality_with_both_father_and_mother {Person Nature : Type}
    (christ : Person)
    (paternal maternal : Nature)
    (fused : Prop)
    (sharesNature : Person → Nature → Prop)
    (divinity : sharesNature christ paternal)
    (humanity : sharesNature christ maternal)
    (composition : fused → ¬ sharesNature christ paternal ∧ ¬ sharesNature christ maternal) :
    ¬ fused ∧ (sharesNature christ paternal ∧ sharesNature christ maternal) := by
  exact ⟨fun h => (composition h).1 divinity, divinity, humanity⟩

/-- III.7. A distinct response takes God personally in Augustine’s objection about the composition of the person. If the term designates the very person, it cannot designate a proper part of that person. Compare pl-l3d7c2-d1e240 and pl-l3d7c2-d1e252. SCTA pl-l3d7c2-d1e255. -/
theorem the_personal_reading_of_god_in_the_parts_objection_excludes_self_parthood {Person : Type}
    (word calledGod : Person)
    (properPart : Person → Person → Prop)
    (subsistsBefore inTwo ordinaryWhole : Person → Prop)
    (reading : calledGod = word)
    (part : ∀ x, ¬ properPart x x)
    (priorExistence : subsistsBefore word)
    (twoNatures : inTwo word)
    (composition : ∀ p, ordinaryWhole p → ¬ subsistsBefore p) :
    ¬ properPart calledGod word ∧ inTwo word ∧ ¬ ordinaryWhole word := by
  have whole := the_preexistent_person_is_not_a_new_whole_first_constituted_from_parts word subsistsBefore inTwo ordinaryWhole priorExistence twoNatures composition
  exact ⟨fun supposition => part word (reading ▸ supposition), whole⟩

/-- III.7. Augustine acknowledges the expression homo dominicus in other writers and allows a possible defense while retracting his own use; the Mediator himself is Lord. SCTA pl-l3d7c3-d1e117, pl-l3d7c3-d1e120. -/
theorem augustines_retraction_allows_a_defensible_expression_to_be_dispreferred {Formula : Type}
    (manIsGod lordsMan : Formula)
    (defensible usedByCatholic commended : Formula → Prop)
    (confession : commended manIsGod)
    (defense : defensible lordsMan)
    (precedent : usedByCatholic lordsMan)
    (retraction : ¬ commended lordsMan) :
    manIsGod ≠ lordsMan ∧ (∃ f, defensible f ∧ usedByCatholic f ∧ ¬ commended f) ∧ ¬ (∀ f, defensible f → usedByCatholic f → commended f) := by
  exact ⟨fun same => retraction (same ▸ confession), ⟨lordsMan, defense, precedent, retraction⟩, fun general => retraction (general lordsMan defense precedent)⟩

/-- III.7. The third school invokes John of Damascus on the direction of the Incarnation. His own explanation excludes an independently subsisting humanity before the assumption. The temporal difference is supported by the earlier Augustinian distinction. SCTA pl-l3d7c2-d1e261, pl-l3d7c2-d1e307, pl-l3d7c2-d1e311. -/
theorem the_prior_divine_subject_and_the_absence_of_a_separately_subsisting_man_explain_the_direction_of_assumption {Person Title Stage : Type}
    (word flesh : Title)
    (son : Person)
    (early late : Stage)
    (names : Title → Person)
    (divineAs humanAs : Person → Stage → Prop)
    (subjectOfUnion : Person → Prop)
    (wordNames : names word = son)
    (fleshNames : names flesh = son)
    (divinity : ∀ t, divineAs son t)
    (prior : ¬ humanAs son early)
    (incarnation : humanAs son late)
    (union : subjectOfUnion son)
    (unique : ∀ p, subjectOfUnion p → p = son) :
    (∃ p, subjectOfUnion p ∧ divineAs p early ∧ humanAs p late) ∧ ¬ (∃ p, subjectOfUnion p ∧ humanAs p early) ∧ names word = names flesh := by
  obtain ⟨namesOne, before, after, _⟩ := the_human_and_divine_titles_name_one_son_despite_their_different_temporal_conditions word flesh son early late names divineAs humanAs wordNames fleshNames divinity prior incarnation
  refine ⟨⟨son, union, fleshNames ▸ before.1, wordNames ▸ after.2⟩, ?_, namesOne⟩
  rintro ⟨p, u, wasHuman⟩
  exact before.2 (fleshNames.symm ▸ (unique p u ▸ wasHuman))

/-- III.7. The third school applies Augustine’s rule for nature and habit to Philippians. Divinity accounts for equality and the servant condition for inferiority in the same Son. SCTA pl-l3d7c2-d1e292, pl-l3d7c2-d1e295. -/
theorem inequality_through_the_assumed_condition_and_equality_by_nature_do_not_divide_the_person {Nature Person : Type}
    (divine human : Nature)
    (son father : Person)
    (equalAs lessAs : Person → Person → Nature → Prop)
    (assumed : Person → Nature → Prop)
    (equality : equalAs son father divine)
    (servant : assumed son human)
    (lowRule : ∀ p, assumed p human → lessAs p father human)
    (strict : ∀ n, lessAs son father n → ¬ equalAs son father n) :
    divine ≠ human ∧ (∃ p, equalAs p father divine ∧ lessAs p father human) ∧ ¬ (∀ n, lessAs son father n → equalAs son father n) := by
  have lesser := lowRule son servant
  have indexed := the_sons_equality_and_inferiority_are_indexed_to_distinct_natures divine human son father equalAs lessAs equality lesser strict
  exact ⟨indexed.1, indexed.2, fun combine => strict human lesser (combine human lesser)⟩

/-- III.7. The subject in whom God is glorified in John 13:31 is one and the same under the two filial titles. The distinction between personal bearer and nature remains necessary even where the local text reads neuter aliud. SCTA pl-l3d7c2-d1e179, pl-l3d7c2-d1e182. -/
theorem the_one_in_whom_god_is_glorified_can_be_called_son_of_man_and_son_of_god_without_confusing_the_natures {Nature Person : Type}
    (divine human : Nature)
    (word sonOfGod sonOfMan : Person)
    (united : Person → Nature → Nature → Prop)
    (glorifiedIn : Person → Person → Prop)
    (god : Person)
    (union : united word divine human)
    (distinct : divine ≠ human)
    (divineTitle : sonOfGod = word)
    (humanTitle : sonOfMan = word)
    (verse : glorifiedIn god sonOfMan) :
    sonOfMan = sonOfGod ∧ (glorifiedIn god sonOfMan ∧ glorifiedIn god sonOfGod) ∧ ¬ (∀ p x y, united p x y → x = y) := by
  have earlier := natural_difference_and_a_single_personal_bearer_reconcile_the_two_formulations divine human word united sonOfGod sonOfMan union distinct divineTitle humanTitle
  exact ⟨earlier.1.symm, ⟨verse, earlier.1.symm ▸ verse⟩, earlier.2⟩

/-- III.7. The third proposal distributes the two natures over two modes. Its temporal account of the one Son distinguishes the humanity that comes to adhere from divinity intrinsically present throughout. SCTA pl-l3d7c3-d1e132. -/
theorem the_third_schools_two_modes_allow_a_newly_adhering_humanity_in_one_continuously_divine_subject {Nature Time : Type}
    (divinity humanity : Nature)
    (early late : Time)
    (intrinsic adheres : Nature → Time → Prop)
    (divine : ∀ t, intrinsic divinity t)
    (precedence : ¬ adheres humanity early)
    (assumed : adheres humanity late)
    (humanMode : ∀ t, adheres humanity t → ¬ intrinsic humanity t) :
    (intrinsic divinity early ∧ ¬ adheres humanity early) ∧ (intrinsic divinity late ∧ adheres humanity late) ∧ divinity ≠ humanity ∧ ¬ (∀ n, adheres n late → intrinsic n late) := by
  have history := a_new_predicate_of_the_humanity_can_coexist_with_continuous_divinity early late (intrinsic divinity) (adheres humanity) divine precedence assumed
  have unlike := humanMode late history.2.1.2
  refine ⟨history.1,history.2.1,?_,fun sameMode => unlike (sameMode humanity assumed)⟩
  intro sameNature
  exact unlike (sameNature ▸ history.2.1.1)

/-- III.7. Gennadius gives a consequence of transmutation and applies it bilaterally. Retaining both real substances rules out both a divine substance lost in becoming human and a human substance lost in deification. SCTA pl-l3d7c3-d1e136. -/
theorem gennadiuss_preservation_of_both_substances_excludes_conversion_in_either_direction {Nature : Type}
    (divinity humanity : Nature)
    (survives diminished : Nature → Prop)
    (converted : Nature → Nature → Prop)
    (both : survives divinity ∧ survives humanity)
    (loss : ∀ x y, converted x y → diminished x ∧ ¬ survives x) :
    (¬ converted divinity humanity ∧ ¬ converted humanity divinity) ∧ (∀ x y, survives x → ¬ converted x y) ∧ (∀ x y, converted x y → diminished x) := by
  have preserved : ∀ x y, survives x → ¬ converted x y := fun x y remains change => (loss x y change).2 remains
  exact ⟨⟨preserved divinity humanity both.1,preserved humanity divinity both.2⟩,preserved,fun x y change => (loss x y change).1⟩

/-- III.7. The inquiry into the mode of union can remain open between reported accounts that share the doctrinal limits. The author adapts an Augustinian caution about another question before affirming the integrity of both natures. SCTA pl-l3d7c3-d1e136. -/
theorem upholding_the_two_natures_leaves_open_the_masters_question_about_the_mode_of_personal_union {Account : Type}
    (second third : Account)
    (one composite preservesBoth : Account → Prop)
    (unity : one second ∧ one third)
    (composition : composite second)
    (clothing : ¬ composite third)
    (confession : preservesBoth second ∧ preservesBoth third) :
    second ≠ third ∧ ¬ (∀ x, one x → preservesBoth x → composite x) ∧ ¬ (∀ x, one x → preservesBoth x → ¬ composite x) := by
  have alternatives := agreement_on_personal_unity_leaves_the_reported_accounts_of_composition_distinct second third one composite unity composition clothing
  exact ⟨alternatives.1,fun law => clothing (law third unity.2 confession.2),fun law => law second unity.1 confession.1 composition⟩

/-- III.7. The sentence omitted in the scholastic excerpt provides Augustine’s diagnostic case. An ordinary member of the holy household may take a derivative title without being the Lord, whereas Christ is himself Lord. SCTA pl-l3d7c3-d1e120. -/
theorem the_title_available_to_a_member_of_the_lords_household_cannot_identify_its_bearer_as_the_lord {Person : Type}
    (christ disciple : Person)
    (lord household mayUseDerivative : Person → Prop)
    (mediator : lord christ)
    (servant : household disciple)
    (member : ∀ p, household p → mayUseDerivative p)
    (subordinate : ¬ lord disciple) :
    christ ≠ disciple ∧ (∃ p, mayUseDerivative p ∧ ¬ lord p) ∧ ¬ (∀ p, mayUseDerivative p → lord p) := by
  have applies := member disciple servant
  exact ⟨fun same => subordinate (same ▸ mediator),⟨disciple,applies,subordinate⟩,fun identifies => subordinate (identifies disciple applies)⟩

/-- III.7. The second school offers language about beginning to subsist in two natures and then prefers the active and passive readings of the assumption. A beginning of the joint description of this subject has a different truth condition from a beginning of divinity in him. SCTA pl-l3d7c1-d1e133, pl-l3d7c1-d1e136. -/
theorem a_temporal_beginning_of_the_joint_description_does_not_give_the_incarnate_subject_a_beginning_of_divinity {Stage Person Nature : Type}
    (priorStage incarnation : Stage)
    (son : Person)
    (humanity : Nature)
    (divine human : Stage → Prop)
    (receives : Person → Nature → Stage → Prop)
    (isAssumed : Nature → Person → Stage → Prop)
    (eternity : ∀ t, divine t)
    (before : ¬ human priorStage)
    (after : human incarnation)
    (union : receives son humanity incarnation)
    (passiveVoice : ∀ p n t, isAssumed n p t ↔ receives p n t) :
    (¬ (divine priorStage ∧ human priorStage) ∧ (divine incarnation ∧ human incarnation)) ∧ ¬ (¬ divine priorStage ∧ divine incarnation) ∧ (receives son humanity incarnation ∧ isAssumed humanity son incarnation) := by
  have stages := a_new_predicate_of_the_humanity_can_coexist_with_continuous_divinity priorStage incarnation divine human eternity before after
  exact ⟨⟨fun both => stages.1.2 both.2,stages.2.1⟩,fun start => start.1 stages.1.1,union,(passiveVoice son humanity incarnation).2 union⟩

/-- III.7. Augustine’s source checks the reciprocal formulation against the crucified Lord of glory and the future judgment of the Son of man. Personal identity carries each predication, while its ground specifies which nature is involved. SCTA pl-l3d7c1-d1e136. -/
theorem the_lord_of_glory_can_be_crucified_and_the_son_of_man_can_judge_with_each_act_grounded_in_its_own_nature {Person Nature Act : Type}
    (lordOfGlory sonOfMan : Person)
    (divinity humanity : Nature)
    (cross lastJudgment : Act)
    (groundedIn : Act → Nature → Prop)
    (acts : Person → Act → Prop)
    (identity : lordOfGlory = sonOfMan)
    (passion : acts sonOfMan cross)
    (judge : acts lordOfGlory lastJudgment)
    (flesh : groundedIn cross humanity)
    (power : groundedIn lastJudgment divinity)
    (proper : ∀ a x y, groundedIn a x → groundedIn a y → x = y)
    (different : humanity ≠ divinity) :
    (acts lordOfGlory cross ∧ groundedIn cross humanity ∧ ¬ groundedIn cross divinity) ∧ (acts sonOfMan lastJudgment ∧ groundedIn lastJudgment divinity ∧ ¬ groundedIn lastJudgment humanity) ∧ ¬ (∀ a, acts lordOfGlory a → groundedIn a divinity) := by
  have onlyFlesh : ¬ groundedIn cross divinity := fun h => different (proper cross humanity divinity flesh h)
  have onlyPower : ¬ groundedIn lastJudgment humanity := fun h => different (proper lastJudgment humanity divinity h power)
  have hisPassion : acts lordOfGlory cross := identity.symm ▸ passion
  exact ⟨⟨hisPassion,flesh,onlyFlesh⟩,⟨identity ▸ judge,power,onlyPower⟩,fun all => onlyFlesh (all cross hisPassion)⟩

/-- III.7. Augustine assigns each of the two titles a different ground in the one who assumed and the humanity assumed. The reading reported by the Master distinguishes personal denomination from transferring the identity of the natures. SCTA pl-l3d7c2-d1e197, pl-l3d7c2-d1e218. -/
theorem both_titles_belong_to_the_one_incarnate_person_while_the_grounds_on_which_each_is_true_remain_distinct {Person Nature : Type}
    (word divineBearer humanBearer : Person)
    (divinity humanity : Nature)
    (united : Person → Nature → Nature → Prop)
    (groundsGod groundsMan : Nature → Prop)
    (calledGod calledMan : Person → Prop)
    (union : united word divinity humanity)
    (different : divinity ≠ humanity)
    (eternal : divineBearer = word)
    (temporal : humanBearer = word)
    (godGround : ∀ n, groundsGod n ↔ n = divinity)
    (manGround : ∀ n, groundsMan n ↔ n = humanity)
    (fromGod : groundsGod divinity → calledGod divineBearer)
    (fromMan : groundsMan humanity → calledMan humanBearer) :
    (calledGod humanBearer ∧ calledMan divineBearer) ∧ (groundsGod divinity ∧ ¬ groundsMan divinity) ∧ (groundsMan humanity ∧ ¬ groundsGod humanity) ∧ ¬ (∀ p x y, united p x y → x = y) := by
  have one := natural_difference_and_a_single_personal_bearer_reconcile_the_two_formulations divinity humanity word united divineBearer humanBearer union different eternal temporal
  have g := (godGround divinity).2 rfl
  have h := (manGround humanity).2 rfl
  exact ⟨⟨one.1 ▸ fromGod g,one.1.symm ▸ fromMan h⟩,⟨g,fun wrong => different ((manGround divinity).1 wrong)⟩,⟨h,fun wrong => different ((godGround humanity).1 wrong).symm⟩,one.2⟩

/-- III.7. In Augustine’s original paragraph the taker and the humanity taken are united in a person already counted within the Trinity. This is the explicitly omitted middle sentence about the absence of a fourth person, and supplies a check on the reported reply. SCTA pl-l3d7c2-d1e117, pl-l3d7c2-d1e209, pl-l3d7c2-d1e218. -/
theorem counting_the_person_of_the_assumed_humanity_among_the_divine_persons_adds_no_fourth_to_the_three {Person : Type}
    (father word spirit humanBearer : Person)
    (inTrinity bearsAssumedHumanity : Person → Prop)
    (three : ∀ p, inTrinity p ↔ p = father ∨ p = word ∨ p = spirit)
    (personal : humanBearer = word)
    (assumed : bearsAssumedHumanity humanBearer)
    (only : ∀ p, bearsAssumedHumanity p → p = humanBearer)
    (distinct : father ≠ word ∧ spirit ≠ word) :
    (inTrinity humanBearer ∧ bearsAssumedHumanity word) ∧ (¬ bearsAssumedHumanity father ∧ ¬ bearsAssumedHumanity spirit) ∧ (∀ p, (inTrinity p ∨ bearsAssumedHumanity p) ↔ inTrinity p) := by
  have member : inTrinity word := (three word).2 (Or.inr (Or.inl rfl))
  have same : ∀ p, bearsAssumedHumanity p → p = word := fun p h => (only p h).trans personal
  refine ⟨⟨personal.symm ▸ member,personal ▸ assumed⟩,⟨fun h => distinct.1 (same father h), fun h => distinct.2 (same spirit h)⟩,?_⟩
  intro p
  exact ⟨fun h => h.elim id (fun bearing => (same p bearing).symm ▸ member), Or.inl⟩

end Lombard
