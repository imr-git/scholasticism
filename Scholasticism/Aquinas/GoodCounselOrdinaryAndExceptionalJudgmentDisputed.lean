import Scholasticism.Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed
import Scholasticism.Aquinas.PrudenceCounselAndJudgment

namespace Aquinas.GoodCounselOrdinaryAndExceptionalJudgmentDisputed

/-- II-II.51.1, arg. 1. The objection invokes Augustine’s exclusion of a bad use of virtue and attributes an apparent misuse to the habit of counseling well. -/
theorem an_apparent_case_of_skillful_bad_counsel_excludes_virtue_only_if_the_skill_is_identified_with_eubulia
    {H A : Type}
    (virtue : H → Prop)
    (badUse : A → H → Prop)
    (eubulia : H)
    (proposedCounsel : A)
    (identification : badUse proposedCounsel eubulia)
    (augustine : ∀ a h, virtue h → ¬ badUse a h) :
    ¬ virtue eubulia := fun h => augustine proposedCounsel eubulia h identification

/-- II-II.51.1, arg. 2. The objection moves from uncertainty in counsel to exclusion of the excellence of the power that inquires. -/
theorem the_objection_from_doubt_treats_the_imperfection_of_an_inquirys_start_as_an_imperfection_of_its_habit
    {H : Type}
    (beginsInDoubt perfect virtue : H → Prop)
    (eubulia : H)
    (inquiry : beginsInDoubt eubulia)
    (transfer : ∀ h, beginsInDoubt h → ¬ perfect h)
    (definitionOfVirtue : ∀ h, virtue h → perfect h) :
    ¬ virtue eubulia := fun h => transfer eubulia inquiry (definitionOfVirtue eubulia h)

/-- II-II.51.1, arg. 3. The objection adduces just people who are slow in counsel and contrasts them with skillful but sinful persons. The formal instance concerns the breadth of skill required. -/
theorem a_person_slow_at_a_particular_advisory_task_defeats_universal_skill_only_if_the_virtue_requires_it
    {P : Type}
    (just slowInCase goodCounselEverywhere : P → Prop)
    (person : P)
    (instanceReported : just person ∧ slowInCase person)
    (criterion : ∀ p, goodCounselEverywhere p → ¬ slowInCase p) :
    ¬ (∀ p, just p → goodCounselEverywhere p) := fun h => criterion person (h person instanceReported.1) instanceReported.2

/-- II-II.51.1, s. c.. The contrary joins Aristotle’s identification of right counsel with the perfection of right reason required by the account of virtue. -/
theorem aristotles_account_of_rectitude_in_counsel_connects_eubulia_with_the_goodness_of_inquiry
    {H : Type}
    (rightCounsel perfectsPracticalReason virtue : H → Prop)
    (eubulia : H)
    (ethics : rightCounsel eubulia)
    (rationalAct : ∀ h, rightCounsel h → perfectsPracticalReason h)
    (criterion : ∀ h, perfectsPracticalReason h → virtue h) :
    virtue eubulia := criterion eubulia (rationalAct eubulia ethics)

/-- Two necessary checks in Aquinas's comparison. Other conditions of good counsel enter the third reply. -/
def passesMeansAndEnd (endGood meansGood : Bool) : Bool := endGood && meansGood

/-- II-II.51.1, ad 1. Classification of the end and the means in this limited test. -/
theorem sound_counsel_excludes_both_a_bad_end_and_a_bad_means_to_a_good_end :
    (∀ e m, passesMeansAndEnd e m = true ↔ e = true ∧ m = true) ∧
    (∀ m, passesMeansAndEnd false m = false) ∧ passesMeansAndEnd true false = false := by
  constructor
  · intro e m
    cases e <;> cases m <;> decide
  · exact ⟨fun _ => rfl, rfl⟩

/-- II-II.51.1, ad 2. The reply locates perfection in the human exercise of inquiry while leaving the initial uncertainty of contingent matters in place. -/
theorem a_process_beginning_in_uncertainty_can_be_excellent_as_a_human_way_of_inquiring
    {A : Type}
    (beginsInDoubt proceedsWell : A → Prop)
    (inquiry : A)
    (uncertainty : beginsInDoubt inquiry)
    (fittingMethod : proceedsWell inquiry) :
    ¬ (∀ a, beginsInDoubt a → ¬ proceedsWell a) := fun h => h inquiry uncertainty fittingMethod

/-- II-II.51.1, ad 3. The reply adds suitable time, firmness and other circumstances to finding a means. The formal case isolates the timing requirement. -/
theorem a_suitable_option_discovered_at_the_wrong_time_can_fail_a_condition_of_good_counsel
    {A : Type}
    (findsMeans timely goodCounsel : A → Prop)
    (advice : A)
    (discovery : findsMeans advice)
    (late : ¬ timely advice)
    (condition : ∀ a, goodCounsel a → timely a) :
    findsMeans advice ∧ ¬ goodCounsel advice := ⟨discovery, fun h => late (condition advice h)⟩

/-- II-II.51.2, arg. 1. The objection takes the shared description of prudence and eubulia as an identity criterion. -/
theorem being_good_at_counsel_identifies_two_habits_only_if_this_predication_singles_out_one_habit
    {H : Type}
    (goodAtCounsel : H → Prop)
    (prudence eubulia : H)
    (ethics : goodAtCounsel prudence)
    (definitionOfEubulia : goodAtCounsel eubulia)
    (identifies : ∀ x y, goodAtCounsel x → goodAtCounsel y → x = y) :
    prudence = eubulia := identifies prudence eubulia ethics definitionOfEubulia

/-- II-II.51.2, arg. 2. The objector invokes the end common to the whole life and treats it as sufficient to identify two habits. -/
theorem a_common_final_end_implies_identity_of_habit_only_if_it_determines_every_habits_species
    {H E : Type}
    (ultimate : H → E)
    (eubulia prudence : H)
    (wholeLife : ultimate eubulia = ultimate prudence)
    (unrestricted : ∀ x y, ultimate x = ultimate y → x = y) :
    eubulia = prudence := unrestricted eubulia prudence wholeLife

/-- II-II.51.2, arg. 3. The objector transfers a proposed identity of intellectual offices in speculation to the practical case. -/
theorem the_speculative_analogy_requires_the_same_habit_for_discovery_and_final_determination
    {H : Type}
    (inquires decides : H → Prop)
    (eubulia prudence : H)
    (search : inquires eubulia)
    (conclusionGiven : decides prudence)
    (analogy : ∀ x y, inquires x → decides y → x = y) :
    eubulia = prudence := analogy eubulia prudence search conclusionGiven

/-- II-II.51.2, s. c.. The contrary uses Aristotle’s account of prudence as directive and denies that this is the proper act of counsel. -/
theorem a_directive_act_proper_to_prudence_and_absent_from_eubulia_separates_the_habits
    {H : Type}
    (commands : H → Prop)
    (prudence eubulia : H)
    (directive : commands prudence)
    (advisory : ¬ commands eubulia) :
    prudence ≠ eubulia := fun h => advisory (h ▸ directive)

/-- II-II.51.2, ad 1. Aquinas ascribes the same counsel imperatively to prudence and elicitedly to eubulia. The two relations to one act allow different proper offices. -/
theorem directing_an_inquiry_and_eliciting_that_inquiry_can_be_ascribed_to_different_habits
    {H A : Type}
    (directs elicits : H → A → Prop)
    (prudence eubulia : H)
    (inquiry : A)
    (command : directs prudence inquiry)
    (counsel : elicits eubulia inquiry)
    (distinction : ¬ elicits prudence inquiry) :
    directs prudence inquiry ∧ elicits eubulia inquiry ∧ prudence ≠ eubulia := ⟨command, counsel, fun h => distinction (h ▸ counsel)⟩

/-- II-II.51.2, ad 2. Aquinas orders discovery and judgment to command and to the good of living well. The earlier theorem on intellectual virtues proves both subordinate relations. -/
theorem the_proximate_order_of_counsel_and_judgment_to_command_explains_their_subordination_despite_a_shared_end
    {H A : Type}
    (perfectedAct : H → A)
    (ordered : A → A → Prop)
    (subordinate : H → H → Prop)
    (counsel verdict prudence : H)
    (discovery : ordered (perfectedAct counsel) (perfectedAct prudence))
    (assessment : ordered (perfectedAct verdict) (perfectedAct prudence))
    (priority : ∀ x y, ordered (perfectedAct x) (perfectedAct y) → subordinate x y) :
    subordinate counsel prudence ∧ subordinate verdict prudence := Aquinas.MoralIntellectualVirtues.counsel_and_judgment_are_ordered_to_command perfectedAct ordered subordinate counsel verdict prudence discovery assessment priority

/-- II-II.51.2, ad 3. Aquinas distinguishes dialectic and demonstrative science by the immediately intended result of the respective disciplines. -/
theorem the_speculative_distinction_between_dialectical_discovery_and_demonstrative_determination_defeats_the_claim_of_a_single_proper_office
    {H E : Type}
    (proximateEnd : H → E)
    (dialectic demonstration : H)
    (discovery determination : E)
    (offices : proximateEnd dialectic = discovery ∧ proximateEnd demonstration = determination)
    (distinction : discovery ≠ determination) :
    dialectic ≠ demonstration := fun h => distinction (offices.1.symm.trans ((congrArg proximateEnd h).trans offices.2))

/-- II-II.51.3, arg. 1. The objector brings the apparent natural presence of synesis under the claim that virtue is not naturally present as such. -/
theorem identifying_natural_aptitude_with_the_finished_habit_underlies_the_objection_to_synesis_as_virtue
    {H : Type}
    (whollyNatural virtue : H → Prop)
    (synesis : H)
    (ethicsReading : whollyNatural synesis)
    (acquisition : ∀ h, virtue h → ¬ whollyNatural h) :
    ¬ virtue synesis := fun h => acquisition synesis h ethicsReading

/-- II-II.51.3, arg. 2. The objection conflates an isolated correct judgment without a command with possession of the virtue ascribed to the good. -/
theorem the_argument_from_sound_judgment_in_a_bad_person_assumes_a_judgment_alone_proves_the_habit
    {P : Type}
    (judgesCorrectly morallyGood possessesSynesis : P → Prop)
    (person : P)
    (instanceReported : judgesCorrectly person ∧ ¬ morallyGood person)
    (restriction : ∀ p, possessesSynesis p → morallyGood p) :
    ¬ (∀ p, judgesCorrectly p → possessesSynesis p) := fun h => instanceReported.2 (restriction person (h person instanceReported.1))

/-- II-II.51.3, arg. 3. The objection asserts failure in command always entails defective judgment and from this makes a further directive virtue look unnecessary. -/
theorem making_every_defective_command_depend_on_defective_judgment_makes_correct_judgment_sufficient_for_correct_command
    {A : Type}
    (soundJudgment soundCommand : A → Prop)
    (act : A)
    (sound : soundJudgment act)
    (allegedDependence : ∀ a, ¬ soundCommand a → ¬ soundJudgment a) :
    ¬ (¬ soundCommand act) := fun h => allegedDependence act h sound

/-- II-II.51.3, s. c.. Given that good counsel is a virtue the argument concludes by the proposed ranking of judgment as a higher perfection. -/
theorem the_contrary_ranks_right_judgment_after_counsel_and_transfers_the_argument_for_excellence_to_it
    {H : Type}
    (virtue : H → Prop)
    (higher : H → H → Prop)
    (eubulia synesis : H)
    (counsel : virtue eubulia)
    (orderOfPerfection : higher synesis eubulia)
    (extension : ∀ x y, higher x y → virtue y → virtue x) :
    virtue synesis := extension synesis eubulia orderOfPerfection counsel

/-- II-II.51.3, ad 1. Aquinas likens a rightly disposed cognitive power to a well-formed mirror. If a decoding reproduces every object, distinct objects must have distinct representations. The theological claims about the origin of a good disposition remain separate. -/
theorem an_undistorting_representation_preserves_distinctions_between_objects_in_a_way_a_distorting_representation_need_not
    {O I : Type}
    (representation : O → I)
    (readBack : I → O)
    (first second : O)
    (faithful : ∀ o, readBack (representation o) = o)
    (distinct : first ≠ second) :
    representation first ≠ representation second := fun h => distinct ((faithful first).symm.trans ((congrArg readBack h).trans (faithful second)))

/-- II-II.51.3, ad 2. The reply locates the possibility of a sound universal judgment alongside error in practical application. -/
theorem correct_universal_assent_by_itself_does_not_secure_correct_judgment_in_a_particular_act
    {P : Type}
    (assentsUniversal judgesThisCaseWell : P → Prop)
    (person : P)
    (universal : assentsUniversal person)
    (particularError : ¬ judgesThisCaseWell person) :
    ¬ (∀ p, assentsUniversal p → judgesThisCaseWell p) := fun h => particularError (h person universal)

/-- II-II.51.3, ad 3. The three-stage analysis gives an explicit case of correct judgment without application. -/
theorem sound_judgment_can_stop_before_the_directive_act_required_for_application :
    ∃ p : Aquinas.PrudenceInAction.PracticalProcess, p.counselled ∧ p.judged ∧ ¬ Aquinas.PrudenceInAction.Applied p :=
  Aquinas.PrudenceInAction.sound_deliberation_and_judgment_can_stop_before_command

/-- II-II.51.4, arg. 1. The objector reads good judgment without limiting it to matters under the usual principles. -/
theorem requiring_synesis_to_cover_every_judgment_would_leave_no_uncovered_exception_for_gnome
    {C : Type}
    (coveredBySynesis exceptional : C → Prop)
    (unrestricted : ∀ c, coveredBySynesis c) :
    ¬ (∃ c, exceptional c ∧ ¬ coveredBySynesis c) := fun h => let ⟨c, _, hc⟩ := h; hc (unrestricted c)

inductive JudgmentOffice where
  | ordinary | exceptional
  deriving DecidableEq

/-- II-II.51.4, arg. 2. Two judgment offices fit between a single source and target office. -/
theorem one_kind_of_counsel_and_one_kind_of_command_do_not_force_one_kind_of_judgment :
    ∃ before : JudgmentOffice → Unit, ∃ after : JudgmentOffice → Unit,
      before .ordinary = before .exceptional ∧ after .ordinary = after .exceptional ∧
      JudgmentOffice.ordinary ≠ JudgmentOffice.exceptional := by
  exact ⟨fun _ => (), fun _ => (), rfl, rfl, by decide⟩

/-- II-II.51.4, arg. 3. The objector subsumes exception under chance and interprets chance as precluding a rational account in every case. -/
theorem the_objection_from_chance_treats_every_rare_exception_as_beyond_rational_judgment
    {C : Type}
    (exceptional byChance rationallyJudged : C → Prop)
    (rarity : ∀ c, exceptional c → byChance c)
    (restriction : ∀ c, byChance c → ¬ rationallyJudged c) :
    ∀ c, exceptional c → ¬ rationallyJudged c := fun c h => restriction c (rarity c h)

/-- II-II.51.4, s. c.. The contrary cites the Ethics for gnome as a special virtue, taken here as membership in its own judgment class. -/
theorem aristotles_specific_name_for_gnome_enters_the_contrary_as_a_classificatory_authority
    {H : Type}
    (separatelyClassified judgmentHabit : H → Prop)
    (gnome : H)
    (ethics : separatelyClassified gnome)
    (classification : ∀ h, separatelyClassified h → judgmentHabit h) :
    ∃ h, separatelyClassified h ∧ judgmentHabit h := ⟨gnome, ethics, classification gnome ethics⟩

/-- II-II.51.4, ad 1. The reply refers back to exceptional cases in the body. Returning a deposit is the same example used in natural law. Its earlier theorem proves failure of the unrestricted ordinary conclusion when the higher obligation is specified. -/
theorem the_deposit_example_of_natural_law_supplies_a_case_outside_unrestricted_application_of_the_ordinary_rule
    {A : Type}
    (deposit harmfulReturn dueReturn : A → Prop)
    (exceptional : A)
    (entrusted : deposit exceptional)
    (danger : harmfulReturn exceptional)
    (judgmentRule : ∀ x, harmfulReturn x → ¬ dueReturn x) :
    ¬ (∀ x, deposit x → dueReturn x) := Aquinas.MoralNaturalLaw.exception_to_returning_a_deposit_leaves_the_common_principle deposit harmfulReturn dueReturn exceptional entrusted danger judgmentRule

/-- II-II.51.4, ad 2. The reply distinguishes discovery from common grounds and judgment by the proper principles of the case, explaining why the number of habits need not match. -/
theorem a_shared_starting_point_of_inquiry_allows_two_different_proper_principles_of_judgment
    {H P : Type}
    (startsFrom judgesBy : H → P)
    (ordinary exceptional : H)
    (commonInquiry : startsFrom ordinary = startsFrom exceptional)
    (differentGrounds : judgesBy ordinary ≠ judgesBy exceptional) :
    startsFrom ordinary = startsFrom exceptional ∧ ordinary ≠ exceptional := ⟨commonInquiry, fun h => differentGrounds (congrArg judgesBy h)⟩

/-- II-II.51.4, ad 3. Aquinas distinguishes the greater range of a discerning human judgment from divine knowledge of all departures from the common course. -/
theorem recognizing_some_exceptional_cases_does_not_require_the_universal_providence_ascribed_to_god
    {C : Type}
    (exceptional humanRecognizes : C → Prop)
    (seen unseen : C)
    (discovered : exceptional seen ∧ humanRecognizes seen)
    (limit : exceptional unseen ∧ ¬ humanRecognizes unseen) :
    (∃ c, exceptional c ∧ humanRecognizes c) ∧ ¬ (∀ c, exceptional c → humanRecognizes c) := ⟨⟨seen, discovered⟩, fun h => limit.2 (h unseen limit.1)⟩

end Aquinas.GoodCounselOrdinaryAndExceptionalJudgmentDisputed
