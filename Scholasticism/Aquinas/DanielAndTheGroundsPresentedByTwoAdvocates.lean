import Scholasticism.Aquinas.TheGuardiansWillAndTheTwoGroundsOfferedForAFall

namespace Aquinas.Prima

/-- ST I. 113.8, arg. 1 Job’s peace in the high places. -/
theorem the_peace_spoken_of_in_job_excludes_discord_of_wills_if_combat_is_taken_in_that_sense
    (Agent : Type)
    (first second : Agent)
    (atPeace discord contend : Agent → Agent → Prop)
    (job : atPeace first second)
    (opposition : ∀ x y, atPeace x y → ¬ discord x y)
    (strictSense : ∀ x y, contend x y → discord x y)
    : ¬ discord first second ∧ ¬ contend first second := by
  have p := opposition _ _ job
  exact ⟨p,fun c => p (strictSense _ _ c)⟩

/-- ST I. 113.8, arg. 2 The unity of the court. -/
theorem charity_and_just_precedence_exclude_rivalry_over_the_final_decision_without_suppressing_disclosure_of_an_adverse_claim
    (Agent Court : Type)
    (first second : Agent)
    (judge : Court)
    (accepts : Agent → Court → Prop)
    (usurps submitsGround : Agent → Prop)
    (order : accepts first judge ∧ accepts second judge)
    (charity : ∀ a, accepts a judge → ¬ usurps a)
    (offices : submitsGround first ∧ submitsGround second)
    : (¬ usurps first ∧ ¬ usurps second ∧ submitsGround first ∧ submitsGround second) ∧ ¬ (∀ a, submitsGround a → usurps a) := by
  have f := charity _ order.1
  exact ⟨⟨f,charity _ order.2,offices⟩,fun rule => f (rule _ offices.1)⟩

/-- ST I. 113.8, arg. 3 A party and its claims. -/
theorem defending_a_cause_known_to_be_unjust_would_be_wrong_even_if_submitting_evidence_prior_to_the_decision_is_permitted
    (Claim : Type)
    (right wrong : Claim)
    (presented endorsed just : Claim → Prop)
    (opposed : just right ∧ ¬ just wrong)
    (hearings : presented right ∧ presented wrong)
    (good : ∀ c, endorsed c → just c)
    : (presented wrong ∧ ¬ endorsed wrong) ∧ right ≠ wrong ∧ ¬ (∀ c, presented c → endorsed c) := by
  have n := fun e => opposed.2 (good _ e)
  exact ⟨⟨hearings.2,n⟩,fun eq => opposed.2 (eq ▸ opposed.1),fun rule => n (rule _ hearings.2)⟩

/-- ST I. 113.8, s. c. The identity supplied by the reading. -/
theorem daniels_twenty_one_days_of_resistance_establish_resistance_between_good_guardians_only_with_the_interpretation_of_the_persian_princes_office
    (Agent : Type)
    (persian gabriel : Agent)
    (protectedKingdom good : Agent → Prop)
    (resists : Agent → Agent → Nat → Prop)
    (report : resists persian gabriel 21)
    (namedOffice : protectedKingdom persian)
    (officeReading : ∀ x, protectedKingdom x → good x)
    (messenger : good gabriel)
    (resistance : ∀ a t, ¬ resists a a t)
    : (∃ x y, good x ∧ good y ∧ x ≠ y ∧ resists x y 21) ∧ good persian := by
  have g := officeReading _ namedOffice
  exact ⟨⟨persian,gabriel,g,messenger,fun eq => resistance gabriel 21 (eq ▸ report),report⟩,g⟩

/-- ST I. 113.8, co. The explanation associated with Jerome. -/
theorem citing_a_peoples_sins_against_immediate_release_and_causing_those_sins_are_distinct_roles
    (Agent Fault : Type)
    (advocate tempter : Agent)
    (lapse : Fault)
    (cites induced : Agent → Fault → Prop)
    (caseFile : cites advocate lapse ∧ ¬ induced advocate lapse)
    (temptation : induced tempter lapse)
    : (cites advocate lapse ∧ induced tempter lapse ∧ advocate ≠ tempter) ∧ ¬ (∀ a f, cites a f → induced a f) := by
  exact ⟨⟨caseFile.1,temptation,fun eq => caseFile.2 (eq ▸ temptation)⟩,fun rule => caseFile.2 (rule _ _ caseFile.1)⟩

/-- ST I. 113.8, co. Gregory’s reading of Daniel and Job. -/
theorem the_prayers_for_release_and_the_remaining_claim_for_captivity_can_be_presented_by_angels_who_agree_on_the_judge
    (Agent Ground : Type)
    (first second : Agent)
    (endOf petition : Agent → Ground)
    (judgment : Ground)
    (counsels : Agent → Prop)
    (common : endOf first = judgment ∧ endOf second = judgment)
    (merits : petition first ≠ petition second)
    (needRevelation : ∀ a, endOf a = judgment → counsels a)
    : (endOf first = endOf second ∧ petition first ≠ petition second) ∧ counsels first ∧ counsels second ∧ first ≠ second := by
  have pc := opposed_petitions_can_share_the_same_ultimate_object_of_will Agent Ground first second endOf petition judgment common merits
  exact ⟨pc,needRevelation _ common.1,needRevelation _ common.2,fun eq => merits (congrArg petition eq)⟩

/-- ST I. 113.8, ad arg. One resolution of the three objections. -/
theorem the_same_two_petitioners_can_preserve_concord_accept_just_precedence_and_present_their_reasons_without_approving_injustice
    (Agent Claim : Type)
    (first second : Agent)
    (ground : Agent → Claim)
    (acceptsJudge : Agent → Prop)
    (endorses : Agent → Claim → Prop)
    (unjust : Claim → Prop)
    (court : acceptsJudge first ∧ acceptsJudge second)
    (opposed : ground first ≠ ground second)
    (order : ∀ a c, acceptsJudge a → unjust c → ¬ endorses a c)
    : (acceptsJudge first ∧ acceptsJudge second ∧ ground first ≠ ground second) ∧ (∀ c, unjust c → ¬ endorses first c ∧ ¬ endorses second c) ∧ first ≠ second := by
  exact ⟨⟨court.1,court.2,opposed⟩,fun c h => ⟨order _ _ court.1 h,order _ _ court.2 h⟩,fun eq => opposed (congrArg ground eq)⟩

end Aquinas.Prima
