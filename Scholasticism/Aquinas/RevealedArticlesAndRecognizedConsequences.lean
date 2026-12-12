import Scholasticism.Aquinas.FiveNotionsAndTheirDifferentCardinalities

namespace Aquinas.Prima

/-- ST I. 32.4, arg. 1 Augustine’s warning and opposite opinions. -/
theorem opposite_judgments_in_a_dangerous_subject_guarantee_an_error_without_identifying_who_holds_it
    (Kind : Type)
    (affirmation denial : Kind)
    (trueOf : Kind → Prop)
    (contraries : trueOf denial ↔ ¬ trueOf affirmation)
    : ¬ (trueOf affirmation ∧ trueOf denial) ∧ (¬ trueOf affirmation ∨ ¬ trueOf denial) := by
  classical
  constructor
  · intro h; exact (contraries.mp h.2) h.1
  · by_cases v : trueOf affirmation
    · exact Or.inr (fun h => contraries.mp h v)
    · exact Or.inl v

/-- ST I. 32.4, arg. 2 Do disputes about signs of recognition reach the persons directly. -/
theorem a_ban_on_conflicting_personal_professions_transfers_to_every_notional_dispute_only_if_its_accounts_determine_those_professions
    (Kind : Type)
    (debate : Kind)
    (notional personal licensed : Kind → Prop)
    (issue : notional debate)
    (transfer : ∀ k, notional k → personal k)
    (ruleOfFaith : ∀ k, personal k → ¬ licensed k)
    : personal debate ∧ ¬ licensed debate := ⟨transfer _ issue,ruleOfFaith _ (transfer _ issue)⟩

/-- ST I. 32.4, s. c. An argument from the list of articles. -/
theorem being_outside_the_list_of_direct_articles_would_leave_a_dispute_open_under_a_direct_articles_only_rule
    (Kind : Type)
    (notion : Kind)
    (direct openToDispute : Kind → Prop)
    (outside : ¬ direct notion)
    (limitOfRule : ∀ k, ¬ direct k → openToDispute k)
    : openToDispute notion ∧ ¬ (∀ k, openToDispute k → direct k) := by
  have h := limitOfRule _ outside
  exact ⟨h,fun r => outside (r _ h)⟩

/-- ST I. 32.4, co. Direct articles. -/
theorem a_directly_received_article_and_its_contrary_cannot_both_be_retained_consistently
    (Kind : Type)
    (article contrary : Kind)
    (trueOf received : Kind → Prop)
    (given : received article)
    (confidence : ∀ k, received k → trueOf k)
    (opposition : trueOf contrary → ¬ trueOf article)
    : trueOf article ∧ ¬ trueOf contrary := by
  have h := confidence _ given
  exact ⟨h,fun c => opposition c h⟩

/-- ST I. 32.4, co. Elkanah and Samuel. -/
theorem denying_samuels_parentage_has_an_indirect_consequence_for_the_truth_of_the_scriptural_record
    (Kind : Type)
    (genealogy principalArticle : Kind)
    (attested trueOf principal : Kind → Prop)
    (account : attested genealogy)
    (authority : ∀ k, attested k → trueOf k)
    (distinction : principal principalArticle ∧ ¬ principal genealogy)
    : trueOf genealogy ∧ genealogy ≠ principalArticle ∧ (¬ trueOf genealogy → ¬ (∀ k, attested k → trueOf k)) := by
  exact ⟨authority _ account,fun e => distinction.2 (e ▸ distinction.1),fun n r => n (r _ account)⟩

/-- ST I. 32.4, co. The moment at which the implication is recognized. -/
theorem maintaining_an_opinion_with_its_recognized_consequence_commits_one_to_a_disputed_article_contrary_to_what_is_received
    (Kind : Type)
    (opinion consequence doctrine : Kind)
    (holds received : Kind → Prop)
    (accepts conflictsWith : Kind → Kind → Prop)
    (position : holds opinion)
    (recognized : accepts opinion consequence)
    (teaching : received doctrine ∧ conflictsWith consequence doctrine)
    (closure : ∀ p q, holds p → accepts p q → holds q)
    : (holds consequence ∧ received doctrine ∧ conflictsWith consequence doctrine) ∧ (∃ d, holds consequence ∧ received d ∧ conflictsWith consequence d) := by
  have h := recognized_consequences_for_revealed_faith Kind holds received accepts conflictsWith closure opinion consequence position recognized ⟨doctrine,teaching⟩
  exact ⟨⟨closure _ _ position recognized,teaching⟩,h⟩

/-- ST I. 32.4, co. Why a later judgment need not imply an earlier judgment. -/
theorem the_same_proposed_opinion_can_precede_public_clarification_and_later_be_maintained_against_a_known_consequence
    (Kind : Type)
    (earlier later : Kind)
    (maintains knowsConflict intendsContrary : Kind → Prop)
    (first : maintains earlier ∧ ¬ knowsConflict earlier ∧ ¬ intendsContrary earlier)
    (nextStage : maintains later ∧ knowsConflict later)
    : (¬ (maintains earlier ∧ knowsConflict earlier) ∧ (maintains later ∧ knowsConflict later)) ∧ earlier ≠ later := ⟨⟨fun h => first.2.1 h.2,nextStage⟩,fun e => first.2.1 (e ▸ nextStage.2)⟩

end Aquinas.Prima
