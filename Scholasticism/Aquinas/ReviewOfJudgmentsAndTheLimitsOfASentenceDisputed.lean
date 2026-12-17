import Scholasticism.Aquinas.TruthConscienceAndTheScopeOfAnAnswerDisputed

namespace Aquinas.ReviewOfJudgmentsAndTheLimitsOfASentenceDisputed

/-- II-II.69.3, arg. 1. Romans 13 supplies a requirement of subjection in the objection. The further claim that every appeal repudiates lawful authority is a disputed reading of the act. -/
theorem the_objection_from_romans_requires_every_appeal_to_amount_to_disobedience
    {A : Type}
    (appeal repudiatesLawfulAuthority sinful : A → Prop)
    (request : A)
    (review : appeal request)
    (identification : ∀ a, appeal a → repudiatesLawfulAuthority a)
    (romans : ∀ a, repudiatesLawfulAuthority a → sinful a) :
    sinful request := romans request (identification request review)

/-- II-II.69.3, arg. 2. The objection relies on a historical bar on appeals from voluntarily chosen arbiters and claims the bar applies still more strongly in the ordinary forum. -/
theorem the_objection_from_arbitration_depends_on_transferring_a_restriction_to_the_ordinary_forum
    {F : Type}
    (barsAppeal : F → Prop)
    (voluntary ordinary : F)
    (arbitration : barsAppeal voluntary)
    (proposedTransfer : barsAppeal voluntary → barsAppeal ordinary) :
    barsAppeal ordinary := proposedTransfer arbitration

/-- II-II.69.3, arg. 3. The objector cites the medieval ten-day period and the limit on repeated appeals. Permissions that are indexed to time challenge its general permanence premise. -/
theorem a_time_limit_challenges_an_unqualified_assumption_of_permanent_permission
    {D : Type}
    (permitted : D → Prop)
    (earlier later : D)
    (withinTime : permitted earlier)
    (expired : ¬ permitted later) :
    ¬ (∀ d e, permitted d → permitted e) := fun h => expired (h earlier later withinTime)

/-- II-II.69.3, s. c.. Acts 25 describes Paul appealing to Caesar. Aquinas adduces the example as permissible, which supplies a counterexample to universal prohibition. -/
theorem pauls_appeal_in_acts_supplies_a_scriptural_case_against_the_unqualified_condemnation_of_appeal
    {A : Type}
    (appeal permissible : A → Prop)
    (paulsRequest : A)
    (acts : appeal paulsRequest)
    (exemplaryReading : permissible paulsRequest) :
    ¬ (∀ a, appeal a → ¬ permissible a) := fun h => h paulsRequest acts exemplaryReading

/-- II-II.69.3, ad 1. Aquinas reads Romans 13 through delegated authority. A lower order can conflict with the superior’s governing rule, so review under that rule need not repudiate authority. -/
theorem review_under_a_superior_rule_can_be_consistent_with_fidelity_to_lawful_authority
    {A : Type}
    (seeksReview followsSuperiorRule rejectsLawfulOrder : A → Prop)
    (petition : A)
    (appeal : seeksReview petition)
    (redress : followsSuperiorRule petition)
    (compatibility : ∀ a, followsSuperiorRule a → ¬ rejectsLawfulOrder a) :
    ¬ (∀ a, seeksReview a → rejectsLawfulOrder a) := fun h => compatibility petition redress (h petition appeal)

/-- II-II.69.3, ad 2. The reply compares the parties’ consent to an arbitrator with an ordinary judge’s commission. Even when both titles belong to one person their sources remain distinct. -/
theorem voluntary_arbitration_and_ordinary_office_have_distinct_sources_of_jurisdiction
    {P : Type}
    (appointedByPublicOffice chosenByParties : P → Prop)
    (judge arbiter : P)
    (commission : appointedByPublicOffice judge)
    (doubleRole : chosenByParties judge)
    (election : chosenByParties arbiter)
    (noCommission : ¬ appointedByPublicOffice arbiter) :
    appointedByPublicOffice judge ∧ chosenByParties judge ∧ ¬ (∀ p, chosenByParties p → appointedByPublicOffice p) := ⟨commission, doubleRole, fun h => noCommission (h arbiter election)⟩

/-- II-II.69.3, ad 3. A finite deliberation interval and later finality. -/
theorem the_same_historical_cutoff_gives_some_time_for_review_and_a_later_time_of_finality :
    (∃ day : Nat, 0 < day ∧ day ≤ 10) ∧ (∀ day : Nat, 10 < day → ¬ day ≤ 10) :=
  ⟨⟨1, by decide, by decide⟩, fun _ => Nat.not_le_of_gt⟩

/-- II-II.69.4, arg. 1. The objector invokes the inclination to preservation. A universal transition from natural inclination to lawful action is an additional normative assumption. -/
theorem the_objection_from_natural_inclination_needs_an_unrestricted_normative_bridge
    {A : Type}
    (naturallyInclined lawful : A → Prop)
    (response : A)
    (inclination : naturallyInclined response)
    (assumedBridge : ∀ a, naturallyInclined a → lawful a) :
    lawful response := assumedBridge response inclination

/-- II-II.69.4, arg. 2. The objection compares different responses under their shared end of preservation and cites Sirach. The transfer of permission requires the further assumption that a common end suffices. -/
theorem the_analogy_from_sirach_depends_on_permission_being_determined_by_a_remote_end_alone
    {A E : Type}
    (purpose : A → E)
    (permissible : A → Prop)
    (first second : A)
    (sharedEnd : purpose first = purpose second)
    (premise : permissible first)
    (transfer : ∀ a b, purpose a = purpose b → permissible a → permissible b) :
    permissible second := transfer first second sharedEnd premise

/-- II-II.69.4, arg. 3. The objection invokes Proverbs 24 on those being led to death and asserts an ordering of obligations to self and neighbor. The scope of the corresponding obligation remains at issue. -/
theorem the_proverbs_objection_moves_from_relief_of_a_neighbor_to_concern_for_oneself
    {P : Type}
    (protectionOwed : P → Prop)
    (self neighbor : P)
    (proverbs : protectionOwed neighbor)
    (priority : protectionOwed neighbor → protectionOwed self) :
    protectionOwed self := priority proverbs

/-- II-II.69.4, s. c.. The contrary invokes Romans 13 on public office. Aquinas’s article distinguishes a just from an unjust sentence, preventing an inference from bare pronouncement to justice. -/
theorem the_contrarys_pauline_argument_presupposes_an_authority_acting_within_its_divinely_described_office
    {S : Type}
    (pronounced just : S → Prop)
    (unjustSentence : S)
    (judicialFact : pronounced unjustSentence)
    (wrong : ¬ just unjustSentence) :
    ¬ (∀ s, pronounced s → just s) := Aquinas.JusticeAndTheAccused.the_pronouncement_of_a_sentence_does_not_alone_establish_its_justice pronounced just unjustSentence judicialFact wrong

/-- II-II.69.4, ad 1. Aquinas treats rational measure as a necessary condition on a permissible response. The mere presence of a natural inclination cannot establish the condition. -/
theorem reason_and_due_measure_limit_what_can_follow_from_an_inclination_to_preservation
    {A : Type}
    (naturalInclination dueMeasure lawful : A → Prop)
    (act : A)
    (inclination : naturalInclination act)
    (disproportion : ¬ dueMeasure act)
    (rationalRule : ∀ a, lawful a → dueMeasure a) :
    naturalInclination act ∧ ¬ lawful act := ⟨inclination, fun h => disproportion (rationalRule act h)⟩

/-- II-II.69.4, ad 2. The reply distinguishes suffering a judicial outcome from being required to cause that outcome oneself. The normative role distinction is the part formalized. -/
theorem a_judgment_placing_a_person_in_a_passive_role_does_not_assign_them_the_role_of_causing_their_own_death
    {P : Type}
    (subjectToOutcome owesSelfCausation : P → Prop)
    (condemned : P)
    (passiveRole : subjectToOutcome condemned)
    (roleLimit : ¬ owesSelfCausation condemned) :
    ¬ (∀ p, subjectToOutcome p → owesSelfCausation p) := fun h => roleLimit (h condemned passiveRole)

/-- II-II.69.4, ad 3. The reply restricts Proverbs 24 by the order of justice. The same constraint on lawful action applies regardless of whether self or neighbor is the beneficiary. -/
theorem the_proverbs_injunction_is_read_within_a_prior_condition_of_justice_for_self_and_neighbor
    {P A : Type}
    (rightfulFor : A → P → Prop)
    (consistentWithJustice : A → Prop)
    (act : A)
    (self neighbor : P)
    (scope : ∀ a p, rightfulFor a p → consistentWithJustice a)
    (injustice : ¬ consistentWithJustice act) :
    ¬ rightfulFor act self ∧ ¬ rightfulFor act neighbor := ⟨fun h => injustice (scope act self h), fun h => injustice (scope act neighbor h)⟩

end Aquinas.ReviewOfJudgmentsAndTheLimitsOfASentenceDisputed
