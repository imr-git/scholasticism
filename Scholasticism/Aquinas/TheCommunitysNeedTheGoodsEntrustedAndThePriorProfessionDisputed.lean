import Scholasticism.Aquinas.TheWorkOfOversightTheSummonsAndTheElectorsJudgmentDisputed

namespace Aquinas.TheCommunitysNeedTheGoodsEntrustedAndThePriorProfessionDisputed

inductive MissionReading where | spiritualReliance | supportPermitted | limitedMandate deriving DecidableEq
def materialPermission : MissionReading → Bool | .supportPermitted => true | _ => false
def firstMissionOrder : MissionReading → Bool | .limitedMandate => true | _ => false
def warnsAboutReliance : MissionReading → Bool | .spiritualReliance => true | _ => false

/-- II-II.185.5, arg. 1. The objector invokes John 10 and Gregory’s interpretation of the wolf as the unjust person oppressing the humble. The earlier proof concerns the moral duty in the situation where the community actually requires this pastor and the care could not otherwise be supplied. -/
theorem the_pastoral_obligation_in_johns_shepherd_discourse_is_breached_where_the_peoples_needed_care_would_be_lost
    {C : Type}
    (needPersonal covered permitted : C → Prop)
    (obligation : C)
    (need : needPersonal obligation)
    (loss : ∀ c, needPersonal c → ¬ covered c)
    (duty : ∀ c, permitted c → covered c) :
    ¬ permitted obligation := Aquinas.EpiscopalOffice.leaving_a_flock_depends_on_whether_its_care_can_be_supplied needPersonal covered permitted obligation need loss duty

/-- II-II.185.5, ad 1. Gregory describes a person concerned with private advantage who leaves the community without needed care. Aquinas distinguishes that moral failure from personal absence which causes the flock no deprivation. The proof fixes on the disputed inference from absence alone. -/
theorem the_hirelings_subordination_of_the_flocks_good_to_private_gain_is_a_question_of_motive_and_effect
    {P : Type}
    (absent losesCare hireling : P → Prop)
    (pastor : P)
    (caseOfCare : absent pastor ∧ ¬ losesCare pastor)
    (description : ∀ p, hireling p → losesCare p) :
    absent pastor ∧ ¬ hireling pastor := ⟨caseOfCare.1,fun h => caseOfCare.2 (description _ h)⟩

/-- II-II.185.5, arg. 2. The objector reads surety for a friend in Proverbs 6 as responsibility for another’s good. He assumes that only the officeholder’s direct act can fulfill this responsibility. Where adequate care is provided by another, a distinction arises between personal performance and fulfilling the undertaking. -/
theorem provoking_a_friend_to_care_in_gregorys_reading_of_proverbs_specifies_a_responsibility_for_an_end
    {P : Type}
    (careDelivered doesPersonally pledgeMet : P → Prop)
    (pastor : P)
    (representative : careDelivered pastor ∧ ¬ doesPersonally pastor)
    (fulfillment : ∀ p, careDelivered p → pledgeMet p) :
    pledgeMet pastor ∧ ¬ doesPersonally pastor := ⟨fulfillment _ representative.1,representative.2⟩

/-- II-II.185.5, ad 2. Aquinas compares a sponsor who fulfills an obligation through another person when prevented from performing it personally. The formal argument preserves the required end and the difference in the person immediately performing the work. -/
theorem a_pastoral_undertaking_can_be_fulfilled_through_adequate_care_provided_by_another
    {P : Type}
    (careDelivered doesPersonally pledgeMet : P → Prop)
    (pastor : P)
    (representative : careDelivered pastor ∧ ¬ doesPersonally pastor)
    (fulfillment : ∀ p, careDelivered p → pledgeMet p) :
    pledgeMet pastor ∧ ¬ doesPersonally pastor := provoking_a_friend_to_care_in_gregorys_reading_of_proverbs_specifies_a_responsibility_for_an_end careDelivered doesPersonally pledgeMet pastor representative fulfillment

/-- II-II.185.5, arg. 3. The objection posits a choice between direct exercise of office and a transfer to a monastery. Aquinas instead distinguishes what the person has undertaken from other forms of perfection. Commitment to the end of one undertaking does not itself add a separate profession. -/
theorem an_obligation_to_pastoral_perfection_has_its_own_object_and_need_not_be_an_obligation_to_every_kind_of_perfection
    {P : Type}
    (pastoral monastic : P → Prop)
    (bishop : P)
    (undertaking : pastoral bishop)
    (noSeparateProfession : ¬ monastic bishop) :
    ¬ (∀ p, pastoral p → monastic p) := fun h => noSeparateProfession (h _ undertaking)

/-- II-II.185.5, ad 3. The reply retains the intention to serve the neighbor when opportunity permits and need requires, without adding a monastic vow. Under its conditional rule the obligation becomes operative in a renewed circumstance of opportunity and need. -/
theorem an_impeded_pastor_can_remain_committed_to_serve_when_both_opportunity_and_need_return
    {C : Type}
    (opportunity need duty : C → Prop)
    (later : C)
    (occasion : opportunity later ∧ need later)
    (continuedPurpose : ∀ c, opportunity c → need c → duty c) :
    duty later := continuedPurpose _ occasion.1 occasion.2

/-- II-II.185.5, s. c.. Aquinas cites Matthew 10 alongside the shepherd passage. Augustine’s Letter 228 to Honoratus compares cases according to whether people must lose necessary ministry, including baptism, reconciliation and consolation. Distinct community needs permit different judgments about the pastor’s obligation. -/
theorem matthews_instruction_and_johns_warning_can_be_read_together_by_referring_each_to_the_care_the_community_needs
    {C : Type}
    (indispensable careSupplied mayBeAbsent : C → Prop)
    (dependent supplied : C)
    (one : indispensable dependent)
    (other : careSupplied supplied)
    (limitOfDuty : ∀ c, indispensable c → ¬ mayBeAbsent c)
    (allowance : ∀ c, careSupplied c → mayBeAbsent c) :
    ¬ mayBeAbsent dependent ∧ mayBeAbsent supplied ∧ dependent ≠ supplied := ⟨limitOfDuty _ one,allowance _ other,fun eq => limitOfDuty _ one (eq ▸ allowance _ other)⟩

/-- II-II.185.6, arg. 1. The objection combines Matthew 19:21 with the bishop’s state of perfection. The earlier result asks whether the person vowed this particular counsel or whether the office requires it. Without either additional ground it does not follow that every bishop must renounce ownership. -/
theorem a_counsel_about_poverty_would_bind_every_bishop_only_if_vowed_or_necessary_to_the_pastoral_work
    {P : Type}
    (vowed requiredByOffice bound : P → Prop)
    (bishop : P)
    (notVowed : ¬ vowed bishop)
    (notRequired : ¬ requiredByOffice bishop)
    (grounds : ∀ p, bound p → vowed p ∨ requiredByOffice p) :
    ¬ bound bishop := Aquinas.EpiscopalOffice.an_episcopal_undertaking_does_not_of_itself_include_a_vow_of_poverty vowed requiredByOffice bound bishop notVowed notRequired grounds

/-- II-II.185.6, ad 1. Aquinas puts Abraham’s wealth alongside the call in Genesis 17:1. A wealthy person can be called to perfection and capable of pursuing it. The formal reading uses those two data to distinguish the instrument of poverty from a condition for even pursuing that end. -/
theorem abrahams_possessions_and_the_call_to_perfection_supply_a_test_for_equating_perfection_with_poverty
    {P : Type}
    (wealthy called capableOfEnd : P → Prop)
    (abraham : P)
    (possessions : wealthy abraham)
    (genesis : called abraham)
    (divineCall : ∀ p, called p → capableOfEnd p) :
    capableOfEnd abraham ∧ ¬ (∀ p, wealthy p → ¬ capableOfEnd p) := ⟨divineCall _ genesis,fun all => all _ possessions (divineCall _ genesis)⟩

/-- II-II.185.6, arg. 2. The objection combines the apostolic succession of bishops with the travel instruction in Matthew 10 and the apostles’ renunciation. An order binding in the first mission can terminate before another mission. The example isolates the assumption about duration needed for the objector’s inference. -/
theorem extending_the_instruction_for_the_apostolic_mission_to_every_successor_requires_a_premise_about_its_duration
    {T : Type}
    (mission binding : T → Prop)
    (first later : T)
    (initial : mission first ∧ binding first)
    (extension : mission later ∧ ¬ binding later) :
    binding first ∧ ¬ (∀ t, mission t → binding t) := ⟨initial.2,fun all => extension.2 (all _ extension.1)⟩

/-- II-II.185.6, ad 2. Jerome’s mystical interpretation concerns reliance on worldly wisdom, Augustine reads permission to receive maintenance, and Chrysostom reads a command for the first mission. Each gives the Gospel text a different immediate force. The finite proof distinguishes the descriptions of these readings, leaving the question of their relative historical force open. -/
theorem the_three_reported_readings_of_the_mission_discourse_distinguish_reliance_permission_and_a_limited_command
:
    (∀ r, warnsAboutReliance r = true ∨ materialPermission r = true ∨ firstMissionOrder r = true) ∧
    (∀ r, materialPermission r = true → firstMissionOrder r = false) ∧
    (∀ r, firstMissionOrder r = true → warnsAboutReliance r = false) ∧
    (∀ r, warnsAboutReliance r = true → materialPermission r = false) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro r <;> cases r <;> decide

/-- II-II.185.6, arg. 3. Jerome’s letter to Nepotian links the name of the clergy with having the Lord as one’s portion. The objection treats any possession as a second, competing portion. Aquinas instead asks whether the concern with possessions subtracts from the worship owed to God. -/
theorem jeromes_account_of_the_lords_portion_concerns_competing_attachment_to_the_goods_possessed
    {P : Type}
    (holds neglects divided : P → Prop)
    (cleric : P)
    (exampleCase : holds cleric ∧ ¬ neglects cleric)
    (conflict : ∀ p, divided p → neglects p) :
    holds cleric ∧ ¬ divided cleric := ⟨exampleCase.1,fun h => exampleCase.2 (conflict _ h)⟩

/-- II-II.185.6, ad 3. The reply assigns the fault to divided effort where care of private goods brings neglect of divine service. Under that interpretation a holder of property whose worship is not diminished supplies a counterexample to possession alone establishing the fault. -/
theorem the_possession_that_diminishes_divine_service_is_identified_by_its_effect_on_attention
    {P : Type}
    (holds neglects divided : P → Prop)
    (cleric : P)
    (exampleCase : holds cleric ∧ ¬ neglects cleric)
    (conflict : ∀ p, divided p → neglects p) :
    holds cleric ∧ ¬ divided cleric := jeromes_account_of_the_lords_portion_concerns_competing_attachment_to_the_goods_possessed holds neglects divided cleric exampleCase conflict

/-- II-II.185.6, s. c.. The cited canon speaks of the bishop’s own or acquired goods. Aquinas uses this as a counterexample to universal exclusion of ownership by episcopal office. The result treats only the property covered by the authority. -/
theorem a_canon_permitting_a_bishop_to_leave_private_property_to_heirs_presupposes_a_case_of_private_ownership
    {P G : Type}
    (bishop : P → Prop)
    (leavesToHeirs owns : P → G → Prop)
    (holder : P)
    (good : G)
    (office : bishop holder)
    (canon : leavesToHeirs holder good)
    (title : ∀ p g, leavesToHeirs p g → owns p g) :
    ¬ (∀ p g, bishop p → ¬ owns p g) := fun all => all _ _ office (title _ _ canon)

/-- II-II.185.7, arg. 1. Ambrose’s exposition of the rich man in Luke 12 reproves withholding superfluity from someone in need. Aquinas reads this also of privately owned goods. A duty from charity and a duty from administering a fund can thus have different grounds. -/
theorem ambroses_obligation_to_meet_need_does_not_depend_solely_on_property_belonging_to_the_church
    {G : Type}
    (privateGood underCharge dueFromCharity : G → Prop)
    (possession : G)
    (title : privateGood possession ∧ ¬ underCharge possession)
    (urgentNeed : ∀ g, privateGood g → dueFromCharity g) :
    dueFromCharity possession ∧ ¬ (∀ g, dueFromCharity g → underCharge g) := ⟨urgentNeed _ title.1,fun h => title.2 (h _ (urgentNeed _ title.1))⟩

/-- II-II.185.7, ad 1. Aquinas says prudence must determine when the concrete need obliges under mortal fault. Two cases of holding property can differ in whether relief is presently due. A common title by itself cannot settle the particular judgment. -/
theorem the_evaluation_of_a_particular_urgent_need_requires_more_than_the_generic_fact_of_ownership
    {C : Type}
    (owns ableAndNeeded dueNow : C → Prop)
    (urgent ordinary : C)
    (one : owns urgent ∧ ableAndNeeded urgent)
    (other : owns ordinary ∧ ¬ dueNow ordinary)
    (requirement : ∀ c, ableAndNeeded c → dueNow c) :
    dueNow urgent ∧ ¬ (∀ c, owns c → dueNow c) := ⟨requirement _ one.2,fun h => other.2 (h _ other.1)⟩

/-- II-II.185.7, arg. 2. The objection reads Isaiah 3:14 through Jerome’s gloss and infers restitution for retention of any surplus. Aquinas distinguishes earmarked church property from private possessions or the holder’s assigned portion. For earmarked funds the earlier proof rules out unrestricted disposal. -/
theorem the_prophets_rebuke_about_the_property_of_the_poor_requires_identifying_which_goods_were_entrusted_for_that_use
    {G : Type}
    (entrusted owned disposable : G → Prop)
    (church privateItem : G)
    (fund : entrusted church)
    (title : owned privateItem)
    (trust : ∀ g, entrusted g → ¬ disposable g) :
    owned privateItem ∧ ¬ disposable church := Aquinas.EpiscopalOffice.administration_of_ecclesiastical_goods_differs_from_ownership_of_private_goods entrusted owned disposable church privateItem fund title trust

/-- II-II.185.7, ad 2. The reply permits moderate aid to a relative out of the holder’s own assigned share where there is need. Ambrose distinguishes meeting that need from diverting resources for enrichment. Both the share concerned and the purpose of the transfer enter the judgment. -/
theorem relieving_a_relatives_need_and_enriching_the_relative_are_different_uses_of_a_personal_allotment
    {A : Type}
    (personalShare relieves enrichment permitted : A → Prop)
    (gift luxury : A)
    (aid : personalShare gift ∧ relieves gift)
    (advantage : enrichment luxury)
    (ruleOfAid : ∀ a, personalShare a → relieves a → permitted a)
    (excess : ∀ a, enrichment a → ¬ permitted a) :
    permitted gift ∧ ¬ permitted luxury ∧ gift ≠ luxury := ⟨ruleOfAid _ aid.1 aid.2,excess _ advantage,fun eq => excess _ advantage (eq ▸ ruleOfAid _ aid.1 aid.2)⟩

/-- II-II.185.7, arg. 3. The objection compares a cleric supported from church goods despite adequate private means with a widow whose household can provide for her in 1 Timothy 5:16. Where another provision is sufficient and urgent needs remain, the shared fund can be preserved for those unable to rely on another resource. -/
theorem first_timothys_provision_for_widows_keeps_community_resources_available_for_those_who_truly_need_them
    {C : Type}
    (ownSupport urgentNeed avoidFund : C → Prop)
    (caseOfNeed : C)
    (wealth : ownSupport caseOfNeed)
    (pressing : urgentNeed caseOfNeed)
    (priority : ∀ c, ownSupport c → urgentNeed c → avoidFund c) :
    avoidFund caseOfNeed := priority _ wealth pressing

/-- II-II.185.7, ad 3. Aquinas confines the strict case to pressing necessity, where the person can be supported from patrimony and the ecclesiastical goods are urgently needed for others. The proof requires all these conditions. Aquinas also allows other legitimate uses under ordinary conditions. -/
theorem available_private_support_and_the_present_need_of_others_jointly_specify_the_conflict
    {C : Type}
    (ownSupport urgentNeed avoidFund : C → Prop)
    (caseOfNeed : C)
    (wealth : ownSupport caseOfNeed)
    (pressing : urgentNeed caseOfNeed)
    (priority : ∀ c, ownSupport c → urgentNeed c → avoidFund c) :
    avoidFund caseOfNeed := first_timothys_provision_for_widows_keeps_community_resources_available_for_those_who_truly_need_them ownSupport urgentNeed avoidFund caseOfNeed wealth pressing priority

/-- II-II.185.7, s. c.. The counterargument observes bishops investing a surplus for later use. It supplies a case of approved expenditure other than immediate relief. Aquinas’s reply to it insists on distinguishing such a surplus from what people need now. -/
theorem setting_aside_a_surplus_for_the_churchs_future_common_good_can_be_a_faithful_use_of_the_entrusted_goods
    {A : Type}
    (futureProvision immediateGift approved : A → Prop)
    (reserve : A)
    (plan : futureProvision reserve ∧ ¬ immediateGift reserve)
    (appropriate : ∀ a, futureProvision a → approved a) :
    approved reserve ∧ ¬ (∀ a, approved a → immediateGift a) := ⟨appropriate _ plan.1,fun h => plan.2 (h _ (appropriate _ plan.1))⟩

/-- II-II.185.7, ad 4. This fourth reply answers the counterargument about investment. Aquinas approves a reserve for future common benefit when present need does not require distribution. Where that need has arisen, holding back the same goods has a different moral description. -/
theorem the_present_need_of_the_poor_changes_the_permissibility_of_saving_an_apparent_surplus_for_tomorrow
    {C : Type}
    (urgent forCommonFuture mayReserve : C → Prop)
    (calm crisis : C)
    (surplus : ¬ urgent calm ∧ forCommonFuture calm)
    (presentNeed : urgent crisis)
    (prudent : ∀ c, ¬ urgent c → forCommonFuture c → mayReserve c)
    (priority : ∀ c, urgent c → ¬ mayReserve c) :
    mayReserve calm ∧ ¬ mayReserve crisis := ⟨prudent _ surplus.1 surplus.2,priority _ presentNeed⟩

/-- II-II.185.8, arg. 1. The objection treats the canon about a monk elected bishop as a release from every regular observance. A case in which the reason for release applies only to an incompatible practice distinguishes that case from the retained practices. -/
theorem release_from_the_yoke_of_the_rule_can_have_a_limited_scope_where_one_observance_and_the_new_office_conflict
    {A : Type}
    (conflicting released : A → Prop)
    (solitude study : A)
    (conflict : conflicting solitude)
    (harmony : ¬ conflicting study)
    (scope : ∀ a, released a ↔ conflicting a) :
    released solitude ∧ ¬ released study := ⟨(scope _).mpr conflict,fun h => harmony ((scope _).mp h)⟩

/-- II-II.185.8, ad 1. Aquinas expressly restricts the canonical release. Applying the earlier continuity proof to a practice covered by the vow and consistent with pastoral office gives a retained obligation after promotion. -/
theorem a_compatible_observance_from_the_earlier_profession_survives_the_release_from_incompatible_practices
    {A : Type}
    (formerlyBound compatible retained : A → Prop)
    (practice : A)
    (prior : formerlyBound practice)
    (consistent : compatible practice)
    (continuation : ∀ a, formerlyBound a → compatible a → retained a) :
    ∃ a, formerlyBound a ∧ retained a := Aquinas.EpiscopalOffice.compatible_religious_observances_can_survive_an_appointment_to_episcopal_office formerlyBound compatible retained practice prior consistent continuation

/-- II-II.185.8, arg. 2. The objection transfers an argument about an earlier particular promise absorbed by a more general profession to the case of a bishop’s earlier religious formation. A habit of study cultivated in the learner can still be required by teaching, so the two relations have different effects. -/
theorem the_relation_of_a_particular_vow_to_a_more_inclusive_one_differs_from_the_relation_of_formation_to_its_completion
    {A : Type}
    (inFormation neededLater : A → Prop)
    (studies sitsAsPupil : A)
    (study : inFormation studies ∧ neededLater studies)
    (school : inFormation sitsAsPupil ∧ ¬ neededLater sitsAsPupil) :
    (∃ a, inFormation a ∧ neededLater a) ∧ (∃ a, inFormation a ∧ ¬ neededLater a) := ⟨⟨studies,study⟩,⟨sitsAsPupil,school⟩⟩

/-- II-II.185.8, ad 2. Aquinas uses the example of the pupil who becomes a teacher. Attendance as a pupil need no longer belong to the new role, while reading and reflection remain suited to it. In the example two acts equally related to the earlier formation differ under the new office. -/
theorem reading_and_reflection_can_remain_proper_to_the_teacher_while_the_role_of_a_pupil_ceases
    {A : Type}
    (inFormation neededLater : A → Prop)
    (studies sitsAsPupil : A)
    (study : inFormation studies ∧ neededLater studies)
    (school : inFormation sitsAsPupil ∧ ¬ neededLater sitsAsPupil) :
    (∃ a, inFormation a ∧ neededLater a) ∧ (∃ a, inFormation a ∧ ¬ neededLater a) := the_relation_of_a_particular_vow_to_a_more_inclusive_one_differs_from_the_relation_of_formation_to_its_completion inFormation neededLater studies sitsAsPupil study school

/-- II-II.185.8, arg. 3. The objection combines changed relations of obedience with power over inherited property. Aquinas distinguishes a power to act on behalf of the church from a private proprietary title. The result is restricted to the goods he says are acquired for the altar. -/
theorem administering_an_inheritance_for_the_church_does_not_establish_the_religious_bishops_private_ownership
    {G : Type}
    (administers belongsToChurch privateTitle : G → Prop)
    (inheritance : G)
    (handling : administers inheritance ∧ belongsToChurch inheritance)
    (ownership : ∀ g, belongsToChurch g → ¬ privateTitle g) :
    administers inheritance ∧ ¬ privateTitle inheritance := ⟨handling.1,ownership _ handling.2⟩

/-- II-II.185.8, ad 3. Aquinas reads a special papal concession as an extension of the term of administration. An authorization to dispose for the ecclesiastical beneficiary beyond the ordinary term need not transfer title to the administrator. His account also distinguishes the perpetuity of a vow from subjection to a particular former superior. -/
theorem a_special_concession_extending_administration_beyond_death_need_not_confer_a_private_power_of_testament
    {G : Type}
    (extended administersAfter owned : G → Prop)
    (item : G)
    (concession : extended item)
    (churchTitle : ¬ owned item)
    (scope : ∀ g, extended g → administersAfter g) :
    administersAfter item ∧ ¬ (∀ g, administersAfter g → owned g) := ⟨scope _ concession,fun h => churchTitle (h _ (scope _ concession))⟩

/-- II-II.185.8, s. c.. The counterargument cites the requirement that a monk ordained for ministry keep his earlier purpose. In the response and reply the continuing purpose requires compatible acts while an incompatible one can be dispensed. These rules together yield at least one continuing obligation and one released practice in the given case. -/
theorem the_canon_requiring_a_former_monk_to_keep_his_profession_extends_to_its_compatible_obligations
    {A : Type}
    (compatible retained released : A → Prop)
    (reading solitude : A)
    (study : compatible reading)
    (conflict : ¬ compatible solitude)
    (continuity : ∀ a, compatible a → retained a)
    (concession : ∀ a, ¬ compatible a → released a) :
    retained reading ∧ released solitude := ⟨continuity _ study,concession _ conflict⟩

end Aquinas.TheCommunitysNeedTheGoodsEntrustedAndThePriorProfessionDisputed
