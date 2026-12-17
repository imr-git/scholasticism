import Scholasticism.Aquinas.ThePracticeBeforeMosesAndTheEfficacyOfRitesUnderTheLaw

namespace Aquinas.FulfilledSignsAndTheApostolicDisputeOverObservance

/-- I-II.103.3, arg. 1. Baruch 4 calls the law everlasting. The objection transfers its duration without distinction to every ceremonial member. -/
theorem baruchs_description_of_an_everlasting_law_extends_to_each_ceremonial_form_only_if_every_part_inherits_the_wholes_duration
    {L : Type}
    (law rite : L)
    (everlasting : L → Prop)
    (partOf : L → L → Prop)
    (baruch : everlasting law)
    (member : partOf rite law)
    (inheritance : ∀ x y, partOf x y → everlasting y → everlasting x) :
    everlasting rite := inheritance rite law member baruch

/-- I-II.103.3, ad 1. Aquinas distinguishes the respect in which each kind of precept lasts. The ceremonial truth endures in the thing to which the rite pointed. -/
theorem the_continuing_moral_obligation_and_the_continuing_truth_of_a_type_do_not_require_continued_observance_of_the_original_ritual_form
    {P : Type}
    (norm rite : P)
    (binds truthEndures : P → Prop)
    (moral : binds norm)
    (accomplished : truthEndures rite)
    (supersession : ¬ binds rite) :
    (binds norm ∧ truthEndures rite ∧ ¬ binds rite) ∧ norm ≠ rite ∧ ¬ (∀ p, truthEndures p → binds p) := ⟨⟨moral,accomplished,supersession⟩,fun e => supersession (e ▸ moral),fun all => supersession (all rite accomplished)⟩

/-- I-II.103.3, arg. 2. The Gospel command concerns a person already cleansed. It shows that the rite could be commanded after the beginning of Jesus’s earthly mission. -/
theorem christs_instruction_to_the_healed_person_witnesses_observance_during_his_ministry_without_yet_locating_the_end_of_its_obligation
    {T : Type}
    (encounter : T)
    (ministry prescribed observed : T → Prop)
    (gospel : ministry encounter ∧ prescribed encounter)
    (use : ∀ t, prescribed t → observed t) :
    (∃ t, ministry t ∧ observed t) ∧ ¬ (∀ t, ministry t → ¬ prescribed t) := ⟨⟨encounter,gospel.1,use encounter gospel.2⟩,fun all => all encounter gospel.1 gospel.2⟩

/-- I-II.103.3, ad 2. John 19 locates completion at the Passion. Matthew 27 ties the torn veil to the same boundary. An earlier command and a subsequent cessation can therefore hold together. -/
theorem the_command_to_the_healed_person_and_the_torn_veil_are_separated_by_the_completion_of_redemption_at_the_passion
    {T : Type}
    (healing passion : T)
    (gospelBegun complete required : T → Prop)
    (ministry : gospelBegun healing ∧ required healing)
    (john : ¬ complete healing ∧ complete passion)
    (cessation : ∀ t, complete t → ¬ required t) :
    (gospelBegun healing ∧ required healing) ∧ ¬ required passion ∧ healing ≠ passion := ⟨ministry,cessation passion john.2,fun e => john.1 (e.symm ▸ john.2)⟩

/-- I-II.103.3, arg. 3. This objection takes seriously the earlier proof of literal reasons independent of prefiguration and now treats one such reason as sufficient for permanent observance. -/
theorem the_persistence_of_a_literal_reason_would_preserve_the_obligation_if_that_reason_remained_sufficient_under_changed_conditions
    {R : Type}
    (rite : R)
    (literalReason stillBinds : R → Prop)
    (worship : literalReason rite)
    (sufficient : ∀ r, literalReason r → stillBinds r) :
    stillBinds rite := sufficient rite worship

/-- I-II.103.3, ad 3. Even a literal rationale answered to an actual historical state of worship. The earlier proof excluding a future profession after fulfillment applies to the qualified cult. -/
theorem a_reason_for_worship_under_faith_in_one_still_to_come_can_cease_to_apply_in_that_form_when_he_has_come
    {R : Type}
    (rite : R)
    (expressesFuture fits remainsBinding : R → Prop)
    (oldCult : expressesFuture rite)
    (relation : ∀ r, fits r → ¬ expressesFuture r)
    (obligation : ∀ r, remainsBinding r → fits r) :
    ¬ fits rite ∧ ¬ remainsBinding rite := by
  have n := Aquinas.MoralCeremonialObligation.a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled expressesFuture fits rite oldCult relation
  exact ⟨n,fun h => n (obligation rite h)⟩

/-- I-II.103.3, arg. 4. The objector treats the abiding objects of commemoration as determining permanently the very signs attached to them. -/
theorem the_enduring_duties_of_imitating_abraham_and_remembering_creation_preserve_the_old_signs_only_on_a_premise_about_unchanging_expression
    {S E : Type}
    (sign sabbath : S)
    (faith creation : E)
    (expresses : S → E → Prop)
    (enduring : E → Prop)
    (stillRequired : S → Prop)
    (references : expresses sign faith ∧ expresses sabbath creation)
    (lasting : enduring faith ∧ enduring creation)
    (permanence : ∀ s e, expresses s e → enduring e → stillRequired s) :
    stillRequired sign ∧ stillRequired sabbath := ⟨permanence sign faith references.1 lasting.1,permanence sabbath creation references.2 lasting.2⟩

open Aquinas.TheSanctuaryItsSignsAndTheSacredCalendar
inductive Commemoration where
  | lordsDay | virginMary | passionAndResurrection | giftOfSpirit
  | apostles | martyrsAndConfessors | churchDedication | angels | allSaints
  deriving DecidableEq
def corresponding : Festival → List Commemoration
  | .daily => []
  | .sabbath => [.lordsDay]
  | .newMoon => [.virginMary]
  | .passover => [.passionAndResurrection]
  | .pentecost => [.giftOfSpirit]
  | .trumpets => [.apostles]
  | .expiation => [.martyrsAndConfessors]
  | .booths => [.churchDedication]
  | .assembly => [.angels,.allSaints]

/-- I-II.103.3, ad 4. The earlier enumeration supplies the seven counted observances and the separate place of the assembly. The new finite relation records Aquinas’s correspondences and both alternatives for the final gathering. -/
theorem the_seven_periodic_feasts_have_distinct_christian_correspondences_in_this_reading_while_aquinas_gives_two_successors_for_the_appended_assembly :
    periodicList.length = 7 ∧ Festival.assembly ∉ periodicList ∧
    periodicList.map corresponding = [[.lordsDay], [.virginMary], [.passionAndResurrection], [.giftOfSpirit], [.apostles], [.martyrsAndConfessors], [.churchDedication]] ∧
    corresponding .assembly = [.angels,.allSaints] := by
  have calendar := the_seven_periodic_solemnities_counted_in_the_reply_have_one_weekly_one_monthly_and_five_yearly_members_apart_from_the_continual_offering_and_the_appended_assembly
  exact ⟨calendar.1,calendar.2.2.2.1,rfl,rfl⟩

/-- I-II.103.3, s. c.. Colossians 2 both lists observances and describes a shadow of things to come. Hebrews 8 supplies the new covenant and the consequence for the earlier legal form. -/
theorem the_shadow_in_colossians_and_the_aging_covenant_in_hebrews_together_limit_judgment_by_food_and_festival
    {R : Type}
    (sabbath : R)
    (shadow belongsToOld noLongerCriterion : R → Prop)
    (colossians : shadow sabbath)
    (earlierLaw : belongsToOld sabbath)
    (hebrews : ∀ r, shadow r → belongsToOld r → noLongerCriterion r) :
    noLongerCriterion sabbath := hebrews sabbath colossians earlierLaw

/-- I-II.103.3, co.. The three positions distinguish the coming means of entry from the goal. Revelation 21 supplies the absence of a temple from the final city and Aquinas retains thanksgiving and praise there. -/
theorem the_christian_state_keeps_heavenly_glory_future_after_the_means_of_entry_are_accomplished_and_therefore_differs_from_both_neighboring_states
    {T : Type}
    (law gospel glory : T)
    (meansFuture goalFuture praise : T → Prop)
    (older : meansFuture law ∧ goalFuture law)
    (newer : ¬ meansFuture gospel ∧ goalFuture gospel)
    (blessed : ¬ meansFuture glory ∧ ¬ goalFuture glory ∧ praise glory) :
    (goalFuture gospel ∧ ¬ meansFuture gospel ∧ praise glory) ∧ law ≠ gospel ∧ gospel ≠ glory ∧ law ≠ glory := ⟨⟨newer.2,newer.1,blessed.2.2⟩,fun e => newer.1 (e ▸ older.1),fun e => blessed.2.1 (e ▸ newer.2),fun e => blessed.1 (e ▸ older.1)⟩

/-- I-II.103.4, arg. 1. The objection argues from the apostles’ reception of the Spirit, Timothy’s circumcision and Paul’s participation in purification. The force is existential and does not grant permission irrespective of motive or date. -/
theorem the_actions_of_paul_in_acts_sixteen_and_twenty_one_supply_a_counterexample_to_a_prohibition_admitting_no_postpassion_qualification
    {R : Type}
    (timothy purification : R)
    (postPassion apostolic gravelyWrong : R → Prop)
    (acts : (postPassion timothy ∧ apostolic timothy) ∧ (postPassion purification ∧ apostolic purification))
    (spirit : ∀ r, apostolic r → ¬ gravelyWrong r) :
    (∃ r, postPassion r ∧ ¬ gravelyWrong r) ∧ ¬ (∀ r, postPassion r → gravelyWrong r) := by
  have h := spirit timothy acts.1.2
  exact ⟨⟨timothy,acts.1.1,h⟩,fun all => h (all timothy acts.1.1)⟩

/-- I-II.103.4, ad 1. Augustine’s three stages distinguish lack of obligatory or expiatory force from wrongful observance. Aquinas contrasts Timothy of Jewish descent with Titus from the Gentiles and excludes reliance on the sign as necessary to salvation. -/
theorem augustines_intermediate_period_allows_timothys_observance_without_imposing_the_sign_upon_titus_or_assuming_it_sufficient_for_salvation
    {P : Type}
    (timothy titus : P)
    (ancestralCommunity trustsSignNecessary mayObserve required : P → Prop)
    (acts : ancestralCommunity timothy ∧ ¬ trustsSignNecessary timothy)
    (galatians : ¬ ancestralCommunity titus)
    (interim : ∀ p, ancestralCommunity p → ¬ trustsSignNecessary p → mayObserve p)
    (noImposition : ∀ p, ¬ required p) :
    (mayObserve timothy ∧ ¬ required timothy ∧ ¬ required titus) ∧ timothy ≠ titus ∧ ¬ (∀ p, mayObserve p → required p) := by
  have permitted := interim timothy acts.1 acts.2
  exact ⟨⟨permitted,noImposition timothy,noImposition titus⟩,fun e => galatians (e ▸ acts.1),fun all => noImposition timothy (all timothy permitted)⟩

/-- I-II.103.4, arg. 2. Galatians 2 reports Peter’s withdrawal. The objection relies on Peter’s office to take that act as an example exempt from blame. -/
theorem peters_withdrawal_at_antioch_proves_unqualified_permission_only_if_his_action_in_this_case_was_above_reproof
    {A : Type}
    (withdrawal : A)
    (performedByPeter blameless : A → Prop)
    (galatians : performedByPeter withdrawal)
    (exampleRule : ∀ a, performedByPeter a → blameless a) :
    blameless withdrawal := exampleRule withdrawal galatians

/-- I-II.103.4, ad 2. The reply favors Augustine’s reading of Galatians 2 over Jerome’s reported reading. Peter could observe for a time. Treating Gentiles in a way that gave scandal supplies the ground of fault in the case. -/
theorem the_truth_of_pauls_scriptural_rebuke_rules_out_a_purely_feigned_reproof_and_the_cause_for_blame_is_the_scandal_to_gentile_believers
    {A : Type}
    (withdrawal observance : A)
    (declaredBlameworthy reallyBlameworthy feignedRebuke causesScandal permitted : A → Prop)
    (canon : declaredBlameworthy withdrawal)
    (truth : ∀ a, declaredBlameworthy a → reallyBlameworthy a)
    (feigning : ∀ a, feignedRebuke a → ¬ reallyBlameworthy a)
    (antioch : causesScandal withdrawal)
    (interim : permitted observance)
    (qualification : ∀ a, causesScandal a → ¬ permitted a) :
    (reallyBlameworthy withdrawal ∧ ¬ feignedRebuke withdrawal) ∧ (permitted observance ∧ ¬ permitted withdrawal) ∧ observance ≠ withdrawal := by
  have actual := truth withdrawal canon
  have barred := qualification withdrawal antioch
  exact ⟨⟨actual,fun h => feigning withdrawal h actual⟩,⟨interim,barred⟩,fun e => barred (e ▸ interim)⟩

/-- I-II.103.4, arg. 3. Acts 15 supplies a concrete binding prohibition promulgated after the Passion. It refutes the claim that everything sharing the outward form is necessarily a grave fault. -/
theorem the_apostolic_decree_in_acts_can_bind_its_gentile_recipients_without_proving_the_permanent_obligation_of_every_earlier_rite
    {R : Type}
    (abstention : R)
    (apostolic afterPassion graveSin : R → Prop)
    (acts : apostolic abstention ∧ afterPassion abstention)
    (rule : ∀ r, apostolic r → ¬ graveSin r) :
    (afterPassion abstention ∧ ¬ graveSin abstention) ∧ ¬ (∀ r, afterPassion r → graveSin r) := by
  have h := rule abstention acts.1
  exact ⟨⟨acts.2,h⟩,fun all => h (all abstention acts.2)⟩

/-- I-II.103.4, ad 3. Aquinas tests mystical and dietary explanations, then favors common life among Jewish and Gentile believers. He distinguishes the accompanying moral prohibition as binding on its own ground. -/
theorem the_temporary_food_rule_for_table_fellowship_and_the_moral_precept_can_occur_in_one_apostolic_decree_under_different_conditions_of_duration
    {R : Type}
    (food moralNorm : R)
    (decreed groundedInFellowship perSeWrong remainsBinding : R → Prop)
    (acts : decreed food ∧ decreed moralNorm)
    (table : groundedInFellowship food)
    (later : ∀ r, groundedInFellowship r → ¬ remainsBinding r)
    (moral : perSeWrong moralNorm)
    (intrinsic : ∀ r, perSeWrong r → remainsBinding r) :
    (decreed food ∧ ¬ remainsBinding food) ∧ (decreed moralNorm ∧ remainsBinding moralNorm) ∧ food ≠ moralNorm := by
  have f := later food table
  have m := intrinsic moralNorm moral
  exact ⟨⟨acts.1,f⟩,⟨acts.2,m⟩,fun e => f (e.symm ▸ m)⟩

/-- I-II.103.4, s. c.. Galatians 5 calls the benefit of Christ incompatible with the insistence at issue. The counterauthority takes exclusion of that benefit to indicate grave fault. -/
theorem the_warning_in_galatians_five_is_a_reductio_of_treating_circumcision_as_a_postpassion_condition_of_christs_saving_benefit
    {A : Type}
    (insistence : A)
    (excludesBenefit grave : A → Prop)
    (paul : excludesBenefit insistence)
    (criterion : ∀ a, excludesBenefit a → grave a) :
    grave insistence := criterion insistence paul

/-- I-II.103.4, co.. Augustine Against Faustus XIX.16 gives the analogy with tensed words. The Summa and Catena use quodammodo where Augustine uses quondam. The argument rests on the formerly future and now accomplished event. -/
theorem the_prophetic_and_accomplished_professions_can_refer_to_one_event_even_though_repeating_the_prophetic_tense_after_its_occurrence_is_false
    {R E : Type}
    (promise accomplishedSign : R)
    (sameEvent : E)
    (refers : R → E)
    (assertsFuture alreadyFulfilled incompatible falseProfession : R → Prop)
    (references : refers promise = sameEvent ∧ refers accomplishedSign = sameEvent)
    (prophecy : assertsFuture promise)
    (completed : alreadyFulfilled promise)
    (temporal : ∀ r, assertsFuture r → alreadyFulfilled r → incompatible r)
    (meaning : ∀ r, incompatible r → falseProfession r)
    (proclamation : ¬ falseProfession accomplishedSign) :
    (refers promise = refers accomplishedSign ∧ falseProfession promise ∧ ¬ falseProfession accomplishedSign) ∧ promise ≠ accomplishedSign := by
  have falsehood := Aquinas.MoralCeremonialObligation.ritual_profession_can_be_assessed_for_truth assertsFuture alreadyFulfilled incompatible falseProfession promise prophecy completed temporal meaning
  exact ⟨⟨references.1.trans references.2.symm,falsehood,proclamation⟩,fun e => proclamation (e ▸ falsehood)⟩

end Aquinas.FulfilledSignsAndTheApostolicDisputeOverObservance
