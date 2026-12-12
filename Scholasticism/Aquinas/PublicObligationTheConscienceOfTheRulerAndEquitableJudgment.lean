import Scholasticism.Aquinas.GeneralRulesParticularJudgmentsAndTheSourcesOfCivilLaw
import Scholasticism.Aquinas.ConscienceJusticeTheRulerAndTheLimitsOfLiteralApplication

namespace Aquinas.PublicObligationTheConscienceOfTheRulerAndEquitableJudgment

/-- I-II.96.1, s. c.. Pomponius reports Theophrastus on frequently recurring cases. Celsus excludes laying down a general rule from a fortuitous single instance. The same feature may distinguish the exceptional case while giving the wrong classification for a recurrent case. -/
theorem pomponius_and_celsus_together_exclude_making_the_exceptional_instance_the_measure_of_what_ordinarily_recurs
    {C : Type}
    (ordinary isolated : C)
    (recurs feature inScope : C → Prop)
    (common : recurs ordinary)
    (singular : feature isolated ∧ ¬ recurs isolated)
    (difference : ¬ feature ordinary)
    (scope : ∀ c, inScope c ↔ recurs c) :
    (inScope ordinary ∧ ¬ inScope isolated) ∧ ¬ (∀ c, feature c ↔ inScope c) := by
  have o := (scope _).2 common
  exact ⟨⟨o,fun h => singular.2 ((scope _).1 h)⟩,fun all => difference ((all _).2 o)⟩

/-- I-II.96.1, co.. Augustine reports Cicero on the endurance aimed at by a constituted city and compares the succession of leaves on an evergreen tree. Continuity of the civic body over different generations requires an inhabitant at each of the two times, not the persistence of one and the same inhabitant at both. -/
theorem a_city_can_continue_with_successive_citizens_even_though_none_of_its_first_generation_remains_at_the_later_time
    {P T : Type}
    (former later : T)
    (first successor : P)
    (citizen : P → T → Prop)
    (generations : citizen first former ∧ citizen successor later)
    (change : ∀ p, citizen p former → ¬ citizen p later) :
    ((∃ p, citizen p former) ∧ (∃ p, citizen p later)) ∧ ¬ (∃ p, citizen p former ∧ citizen p later) ∧ first ≠ successor := by
  exact ⟨⟨⟨first,generations.1⟩,⟨successor,generations.2⟩⟩,fun ⟨p,h⟩ => change _ h.1 h.2,fun eq => change _ generations.1 (eq ▸ generations.2)⟩

/-- I-II.96.1, ad 1. I–II.95.2 established that the fixed amount acquires its force by selection. In the present reply that definite figure serves as a common precept. Two distinct eligible cases can therefore have the same statutory amount without making every initially admissible amount binding. -/
theorem the_ransom_is_determinate_in_price_and_general_in_the_number_of_cases_to_which_the_same_price_applies
    {A C : Type}
    (mina alternative : A)
    (one another : C)
    (allowed selected binding : A → Prop)
    (eligible : C → Prop)
    (amount : C → A)
    (initial : allowed mina ∧ allowed alternative)
    (decree : selected mina ∧ ¬ selected alternative)
    (enactment : ∀ a, binding a ↔ selected a)
    (cases : eligible one ∧ eligible another ∧ one ≠ another)
    (applies : ∀ c, eligible c → amount c = mina) :
    (amount one = amount another ∧ one ≠ another) ∧ binding (amount one) ∧ ¬ binding alternative := by
  have h := Aquinas.GeneralRulesParticularJudgmentsAndTheSourcesOfCivilLaw.aristotles_fixed_ransom_can_be_binding_after_enactment_while_the_unchosen_amount_was_initially_admissible mina alternative allowed selected binding initial decree enactment
  have a := applies _ cases.1
  exact ⟨⟨a.trans (applies _ cases.2.1).symm,cases.2.2⟩,a.symm ▸ h.1.2,h.2.1.2⟩

/-- I-II.96.2, s. c.. Evodius distinguishes what an authority can govern to secure peace from a culpable attachment left to providence. A motive outside the publicly governable domain of that law can still matter to the moral evaluation of the actor. -/
theorem evodiuss_judgment_about_public_peace_and_human_capacity_leaves_the_personal_motive_subject_to_a_different_judgment
    {D : Type}
    (peace motive : D)
    (humanlyGovernable concernsPublicPeace addressed culpable judged : D → Prop)
    (civic : humanlyGovernable peace ∧ concernsPublicPeace peace)
    (civilScope : ∀ d, addressed d ↔ humanlyGovernable d ∧ concernsPublicPeace d)
    (hiddenFault : ¬ humanlyGovernable motive ∧ culpable motive)
    (providence : ∀ d, culpable d → judged d) :
    (addressed peace ∧ judged motive ∧ ¬ addressed motive) ∧ ¬ (∀ d, judged d → addressed d) := by
  have h := providence _ hiddenFault.2
  have n : ¬ addressed motive := fun z => hiddenFault.1 ((civilScope _).1 z).1
  exact ⟨⟨(civilScope _).2 civic,h,n⟩,fun all => n (all _ h)⟩

/-- I-II.96.2, co.. The comparison with children gives a limit on a transfer of disciplinary demands across groups. A single kind of deed can have different treatment even though neither the deed’s identity nor the end of the discipline changes. -/
theorem a_deed_that_an_adult_can_be_required_to_avoid_may_be_tolerated_in_a_child_under_a_rule_measured_by_different_capacities
    {P D : Type}
    (child adult : P)
    (deed : D)
    (canBear mustAvoid : P → D → Prop)
    (capacity : canBear adult deed ∧ ¬ canBear child deed)
    (adultRule : mustAvoid adult deed)
    (feasible : ∀ p d, mustAvoid p d → canBear p d) :
    (mustAvoid adult deed ∧ ¬ mustAvoid child deed) ∧ child ≠ adult ∧ ¬ (∀ p q d, mustAvoid p d → mustAvoid q d) := by
  have n : ¬ mustAvoid child deed := fun h => capacity.2 (feasible _ _ h)
  exact ⟨⟨adultRule,n⟩,fun e => capacity.2 (e ▸ capacity.1),fun all => n (all _ _ _ adultRule)⟩

/-- I-II.96.2, ad 2. Matthew has both the loss of wine and vessel and their preservation when appropriately matched. Aquinas reads the double failure as contempt for what is commanded and deterioration of the people subjected to it. The comparison is conditional on the recipient’s capacity. -/
theorem the_wineskin_comparison_distinguishes_the_loss_of_the_precept_and_the_loss_to_the_learner_from_the_preservation_of_both
    {C : Type}
    (illMatched fitted : C)
    (holdsWine vesselIntact : C → Prop)
    (breaks : ¬ vesselIntact illMatched)
    (spills : ∀ c, ¬ vesselIntact c → ¬ holdsWine c)
    (preservation : holdsWine fitted ∧ vesselIntact fitted) :
    (¬ holdsWine illMatched ∧ ¬ vesselIntact illMatched) ∧ (holdsWine fitted ∧ vesselIntact fitted) ∧ fitted ≠ illMatched := by
  exact ⟨⟨spills _ breaks,breaks⟩,preservation,fun eq => breaks (eq ▸ preservation.2)⟩

/-- I-II.96.3, co.. Cajetan on the third article raises the objection of speculative wisdom. He distinguishes ordering the object itself to a civic end from ordering an activity concerning it by the benefits that follow. His example takes a wise judgment as an effect compatible with the object’s superiority to the city. -/
theorem a_good_above_the_civic_community_can_be_contemplated_in_an_act_that_contributes_to_the_community_through_its_effects
    {O A : Type}
    (object : O)
    (study : A)
    (objectOf : A → O)
    (above civicEnd : O → Prop)
    (formsJudgment servesCommunity : A → Prop)
    (subject : objectOf study = object)
    (higher : above object)
    (orderLimit : ∀ item, above item → ¬ civicEnd item)
    (fruit : formsJudgment study)
    (use : ∀ a, formsJudgment a → servesCommunity a) :
    (¬ civicEnd (objectOf study) ∧ servesCommunity study) ∧ ¬ (∀ a, servesCommunity a → civicEnd (objectOf a)) := by
  have n : ¬ civicEnd (objectOf study) := subject.symm ▸ orderLimit _ higher
  exact ⟨⟨n,use _ fruit⟩,fun all => n (all _ (use _ fruit))⟩

/-- I-II.96.3, ad 2. The established distinction of doing the just act and acting from a perfected habit can be tested by comparing two performances of the same prescription. Equality of the outward deed and its commanded status does not imply equality of the inward manner. -/
theorem a_learner_and_a_just_person_can_perform_the_same_prescribed_deed_and_differ_in_the_manner_from_which_it_proceeds
    {A D : Type}
    (beginner perfected : A)
    (what : A → D)
    (rightDeed commanded perfectedManner : A → Prop)
    (practice : rightDeed beginner)
    (precept : ∀ a, rightDeed a → commanded a)
    (learning : ¬ perfectedManner beginner)
    (skilled : rightDeed perfected ∧ perfectedManner perfected)
    (sameDeed : what beginner = what perfected) :
    (what beginner = what perfected ∧ commanded beginner ∧ commanded perfected) ∧ ¬ (∀ a, commanded a → perfectedManner a) ∧ beginner ≠ perfected := by
  have h := Aquinas.TheGeneralityOfCivilRulesPublicCapacityAndTheActsOfVirtue.a_righteous_deed_can_fall_under_a_precept_before_the_agent_has_the_complete_manner_of_a_virtuous_person beginner rightDeed commanded perfectedManner practice precept learning
  exact ⟨⟨sameDeed,h.1.2,precept _ skilled.1⟩,h.2,fun e => learning (e ▸ skilled.2)⟩

/-- I-II.96.4, arg. 2. Matthew 15 supplies the concrete counterexample behind Aquinas’s objection. A claim of dedication is allowed to displace support for a parent. If the obligation to honor the parent includes that support, the resulting refusal conflicts with the command. This does not settle unrelated human traditions. -/
theorem the_tradition_in_matthew_cannot_release_the_speaker_from_honoring_a_parent_if_its_proclaimed_gift_blocks_the_support_owed
    {P : Type}
    (speaker : P)
    (invokesGift supportsParent honorsParent followsTradition : P → Prop)
    (caseOfGift : invokesGift speaker ∧ followsTradition speaker)
    (tradition : ∀ p, invokesGift p → followsTradition p → ¬ supportsParent p)
    (honor : ∀ p, honorsParent p → supportsParent p) :
    (followsTradition speaker ∧ ¬ honorsParent speaker) ∧ ¬ (∀ p, followsTradition p → honorsParent p) := by
  have n := fun h => tradition _ caseOfGift.1 caseOfGift.2 (honor _ h)
  exact ⟨⟨caseOfGift.2,n⟩,fun all => n (all _ caseOfGift.2)⟩

/-- I-II.96.4, co.. The earlier reply about two independently unjust burdens yields the separate reason for yielding under one of them. Acts 5 supplies another kind of case in which compliance itself is forbidden. The additional reason from the first branch cannot be converted into unconditional permission in the second. -/
theorem a_greater_harm_can_supply_a_reason_to_yield_ones_right_under_an_unjust_burden_without_creating_a_license_to_obey_a_command_against_divine_good
    {N : Type}
    (safe risky idolatrous : N)
    (unjust dutyFromStatute createsFurtherHarm dutyForOthers contrary lawful : N → Prop)
    (burdens : unjust safe ∧ unjust risky)
    (limit : ∀ n, unjust n → ¬ dutyFromStatute n)
    (consequences : ¬ createsFurtherHarm safe ∧ createsFurtherHarm risky)
    (secondary : ∀ n, dutyForOthers n ↔ createsFurtherHarm n)
    (command : contrary idolatrous)
    (precedence : ∀ n, contrary n → ¬ lawful n) :
    (¬ dutyFromStatute risky ∧ dutyForOthers risky) ∧ ¬ lawful idolatrous ∧ ¬ (∀ n, contrary n → lawful n) := by
  have h := Aquinas.ConscienceJusticeTheRulerAndTheLimitsOfLiteralApplication.absence_of_a_duty_from_an_unjust_burden_can_coexist_with_an_independent_reason_to_prevent_a_graver_wrong safe risky unjust dutyFromStatute createsFurtherHarm dutyForOthers burdens limit consequences secondary
  exact ⟨h.2,precedence _ command,fun all => precedence _ command (all _ command)⟩

/-- I-II.96.4, s. c.. First Peter 2:19–20 immediately distinguishes suffering for doing wrong from enduring it while doing good. Both can endure the same outward hardship. Predicating the commended endurance of the latter case does not establish it of the former merely from that material similarity. -/
theorem first_peters_contrast_between_suffering_for_wrongdoing_and_suffering_while_doing_good_leaves_the_cause_of_the_suffering_decisive
    {C : Type}
    (innocent culpable : C)
    (hardship endures doesGood commended : C → Prop)
    (outward : hardship innocent ∧ hardship culpable ∧ endures innocent ∧ endures culpable)
    (reasons : doesGood innocent ∧ ¬ doesGood culpable)
    (commendation : ∀ c, commended c ↔ endures c ∧ doesGood c) :
    (commended innocent ∧ ¬ commended culpable) ∧ ¬ (∀ c, hardship c → endures c → commended c) := by
  have n : ¬ commended culpable := fun h => reasons.2 ((commendation _).1 h).2
  exact ⟨⟨(commendation _).2 ⟨outward.2.2.1,reasons.1⟩,n⟩,fun all => n (all _ outward.2.1 outward.2.2.2)⟩

/-- I-II.96.5, arg. 3. Ulpian immediately distinguishes the Augusta, who receives like privileges by grant and lacks the exemption assigned to the prince. The example tests the inference from sharing a privilege to sharing its ground, before Aquinas distinguishes coercive power from direction. -/
theorem the_prince_and_the_augusta_can_enjoy_the_same_privilege_without_the_augusta_sharing_the_princes_legal_exemption
    {P : Type}
    (prince augusta : P)
    (exempt granted enjoys : P → Prop)
    (personal : exempt prince ∧ ¬ exempt augusta)
    (grant : granted augusta)
    (effect : ∀ p, exempt p ∨ granted p → enjoys p) :
    (enjoys prince ∧ enjoys augusta ∧ ¬ exempt augusta) ∧ ¬ (∀ p, enjoys p → exempt p) := by
  have h := effect _ (Or.inr grant)
  exact ⟨⟨effect _ (Or.inl personal.1),h,personal.2⟩,fun all => personal.2 (all _ h)⟩

/-- I-II.96.5, co.. Aquinas distinguishes being outside the jurisdiction altogether from receiving relief from a subordinate command in just one matter. The same citizen remains under the proconsul and comes under a different direction in the specifically dispensed matter. -/
theorem an_imperial_dispensation_in_one_matter_leaves_the_subject_under_the_proconsuls_direction_in_another
    {M : Type}
    (dispensed ordinary : M)
    (inferior grants lowerBinds : M → Prop)
    (authority : inferior dispensed ∧ inferior ordinary)
    (imperial : grants dispensed ∧ ¬ grants ordinary)
    (priority : ∀ m, lowerBinds m ↔ inferior m ∧ ¬ grants m) :
    (inferior dispensed ∧ ¬ lowerBinds dispensed ∧ lowerBinds ordinary) ∧ ¬ (∀ m, inferior m → lowerBinds m) := by
  have n : ¬ lowerBinds dispensed := fun h => ((priority _).1 h).2 imperial.1
  exact ⟨⟨authority.1,n,(priority _).2 ⟨authority.2,imperial.2⟩⟩,fun all => n (all _ authority.1)⟩

/-- I-II.96.5, ad 3. Innocent III’s decretal concerns existing canons who proposed to retain revenues when absent but deny the equivalent benefit to those admitted later. Either equal treatment under earlier custom or a reasonable future rule requires symmetry. It does not dictate a revenue entitlement solely from the fact of absence. -/
theorem the_decretal_on_troyes_requires_equal_treatment_of_older_and_newer_canons_under_the_rule_concerning_absent_recipients
    {P : Type}
    (older newer : P)
    (absent entitled receives : P → Prop)
    (matched : absent older ∧ absent newer ∧ (entitled older ↔ entitled newer))
    (equality : ∀ p, absent p → (receives p ↔ entitled p)) :
    (receives older ↔ receives newer) ∧ ¬ (receives older ∧ ¬ receives newer) := by
  have eq := ((equality _ matched.1).trans matched.2.2).trans (equality _ matched.2.1).symm
  exact ⟨eq, fun h => h.2 (eq.1 h.1)⟩

/-- I-II.96.6, s. c.. Hilary reads the surrounding prohibition of other gods together with the confession of the one Lord. A prohibition of rivals by itself gives no exclusion of one who shares the very divinity confessed. Aquinas takes the interpretive rule from this argument to a question about a lawgiver’s intention. -/
theorem hilarys_exclusion_of_additional_gods_does_not_by_itself_exclude_the_son_from_the_one_divinity_confessed_by_moses
    {B : Type}
    (rival son : B)
    (otherGod sharesDivinity excluded : B → Prop)
    (rivalry : otherGod rival)
    (confession : sharesDivinity son)
    (distinction : ∀ b, sharesDivinity b → ¬ otherGod b)
    (scope : ∀ b, excluded b ↔ otherGod b) :
    (excluded rival ∧ ¬ excluded son) ∧ ¬ (∀ b, sharesDivinity b → excluded b) := by
  have n : ¬ excluded son := fun h => distinction _ confession ((scope _).1 h)
  exact ⟨⟨(scope _).2 rivalry,n⟩,fun all => n (all _ confession)⟩

/-- I-II.96.6, ad 2. Cajetan asks how article six can connect necessity with an exception if the reply reserves genuinely doubtful cases for literal compliance or consultation. Some cases initially appear doubtful and then become clear, while doubt persists in others. Applying the reply to the two resulting states shows exactly which premise would be lost by treating both kinds of doubt alike. -/
theorem cajetans_distinction_of_cases_ambiguous_at_first_and_cases_still_ambiguous_preserves_the_difference_between_urgency_and_manifest_intention
    {C : Type}
    (apparent doubtfulCase : C)
    (initialDoubt manifest doubtful requiresInterpretation followsWordsOrConsults : C → Prop)
    (initial : initialDoubt apparent ∧ initialDoubt doubtfulCase)
    (clearCase : manifest apparent)
    (distinction : ∀ c, manifest c → ¬ doubtful c)
    (domain : ∀ c, requiresInterpretation c → doubtful c)
    (uncertainty : doubtful doubtfulCase)
    (procedure : ∀ c, doubtful c → followsWordsOrConsults c) :
    (initialDoubt apparent ∧ ¬ requiresInterpretation apparent ∧ followsWordsOrConsults doubtfulCase) ∧ ¬ (∀ c, initialDoubt c → doubtful c) := by
  have h := Aquinas.ConscienceJusticeTheRulerAndTheLimitsOfLiteralApplication.a_manifest_exception_and_a_doubtful_case_give_different_conditions_for_private_judgment_and_consultation apparent doubtfulCase manifest doubtful requiresInterpretation followsWordsOrConsults clearCase distinction domain uncertainty procedure
  exact ⟨⟨initial.1,h.1,h.2.1⟩,fun all => distinction _ clearCase (all _ initial.1)⟩

/-- I-II.96.6, co.. Modestinus grounds a limit on hard interpretation in the purpose of a benefit. The earlier proof about practical certainty preserves the general measure. In the special case, an interpretation defeating this benefit is excluded by the juristic principle, without any inference that the ordinary law was uncertain. -/
theorem a_general_measure_can_be_practically_certain_while_an_exception_defeats_a_harsh_interpretation_destructive_of_its_beneficiaries_good
    {R C I : Type}
    (rule : R)
    (exception : C)
    (strict : I)
    (forMost sufficientlyCertain : R → Prop)
    (fits : R → C → Prop)
    (harms admissible : I → C → Prop)
    (usual : forMost rule)
    (practicalMeasure : ∀ r, forMost r → sufficientlyCertain r)
    (exceptionExists : ¬ fits rule exception)
    (injury : harms strict exception)
    (equity : ∀ i c, admissible i c → ¬ harms i c) :
    (sufficientlyCertain rule ∧ ¬ (∀ c, fits rule c)) ∧ ¬ admissible strict exception := by
  have h := Aquinas.TheGeneralityOfCivilRulesPublicCapacityAndTheActsOfVirtue.the_certainty_appropriate_to_a_contingent_subject_can_ground_a_general_rule_despite_a_genuine_exception rule exception forMost sufficientlyCertain fits usual practicalMeasure exceptionExists
  exact ⟨h,fun a => equity _ _ a injury⟩

/-- I-II.96.4, co.. Equality in the form of a public burden concerns proportion. Two shares of one unit and two units of the relevant measure, assessed at the same positive rate, owe different absolute contributions. Aquinas requires a common end and competent authority in addition to this test. -/
theorem equal_rates_can_distribute_a_common_burden_proportionately_even_when_the_two_contributions_are_unequal_in_amount
    (rate : Nat)
    (positive : 0 < rate) :
    (rate + rate = 2 * rate ∧ rate < 2 * rate) ∧ ¬ (rate = 2 * rate) := by omega

end Aquinas.PublicObligationTheConscienceOfTheRulerAndEquitableJudgment
