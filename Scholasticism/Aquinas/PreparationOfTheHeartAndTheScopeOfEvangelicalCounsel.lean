import Scholasticism.Aquinas.MercyFellowshipAndKindsOfLoveDisputed
import Scholasticism.Aquinas.TheLibertyOfGraceAndTheRightOfThePreacher

namespace Aquinas.PreparationOfTheHeartAndTheScopeOfEvangelicalCounsel

/-- I-II.108.3, arg. 1. The objection measures sufficiency by an express treatment in the Sermon for each command, using the many beyond homicide, adultery and perjury. -/
theorem the_three_expounded_prohibitions_leave_a_missing_case_under_a_requirement_of_separate_comment_on_each_decalogue_precept
    {C : Type}
    (other : C)
    (command discussed : C → Prop)
    (adequate : Prop)
    (otherPrecept : command other ∧ ¬ discussed other)
    (criterion : adequate → (∀ c, command c → discussed c)) :
    ¬ adequate := fun h => otherPrecept.2 (criterion h other otherPrecept.1)

/-- I-II.108.3, ad 1. Aquinas distinguishes an occasion where necessity compels from the mistaken desire for frequent swearing. The same reply treats inward desire to injure and to commit adultery. -/
theorem seeing_reverence_in_a_necessary_oath_does_not_make_frequent_voluntary_swearing_a_good_to_be_chosen_for_itself
    {A : Type}
    (necessaryOath needlessOath : A)
    (required licit preferableWithout : A → Prop)
    (necessity : required necessaryOath)
    (rule : ∀ a, required a → licit a)
    (avoidable : preferableWithout needlessOath)
    (counsel : ∀ a, preferableWithout a → ¬ required a) :
    licit necessaryOath ∧ (¬ required needlessOath ∧ necessaryOath ≠ needlessOath) := by
  have n := counsel needlessOath avoidable
  exact ⟨rule necessaryOath necessity,n,fun h => n (h ▸ necessity)⟩

/-- I-II.108.3, arg. 2. The objection concerns repudiation, requital and enemies. The underlying argument requires an exhaustive restatement of all judicial rules for completeness. -/
theorem the_three_judicial_examples_do_not_exhaust_the_legal_class_when_another_previous_rule_was_also_judicial
    {R : Type}
    (restitution : R)
    (judicial singledOut : R → Prop)
    (sufficient : Prop)
    (restoration : judicial restitution ∧ ¬ singledOut restitution)
    (exhaustive : sufficient → (∀ r, judicial r → singledOut r)) :
    ¬ sufficient := fun h => restoration.2 (exhaustive h restitution restoration.1)

/-- I-II.108.3, ad 2. The reply distinguishes two errors: treating a permitted act as inherently just, and treating the just end of a law as licensing spite, greed or hatred. This deduction treats the restitution example. -/
theorem a_claim_to_restoration_can_be_justified_while_cupidity_as_the_motive_for_asserting_it_is_excluded
    {C : Type}
    (debtorCase : C)
    (owesRestoration justiceGround greedGround motivePermitted : C → Prop)
    (caseOfDebt : owesRestoration debtorCase)
    (justice : ∀ c, owesRestoration c → justiceGround c)
    (avarice : greedGround debtorCase)
    (limit : ∀ c, greedGround c → ¬ motivePermitted c) :
    (justiceGround debtorCase ∧ ¬ motivePermitted debtorCase) ∧ ¬ (∀ c, justiceGround c → motivePermitted c) := by
  have j := justice debtorCase caseOfDebt
  have g := limit debtorCase avarice
  exact ⟨⟨j,g⟩,fun all => g (all debtorCase j)⟩

/-- I-II.108.3, arg. 3. The Sermon’s teaching on the other sorts of precept leaves ceremonial observance unmentioned in this discussion. -/
theorem silence_on_a_ceremonial_precept_signifies_insufficient_moral_instruction_only_if_every_mosaic_category_must_be_reset
    {C : Type}
    (rite : C)
    (oldPrecept restated : C → Prop)
    (completeTeaching : Prop)
    (silence : oldPrecept rite ∧ ¬ restated rite)
    (criterion : completeTeaching → (∀ c, oldPrecept c → restated c)) :
    ¬ completeTeaching := fun h => silence.2 (criterion h rite silence.1)

/-- I-II.108.3, ad 3. The answer distinguishes the enduring moral claim, discretion about judicial determination, and fulfilled ceremonies. Jesus contrasts Gerizim and Jerusalem with worship in spirit and truth. -/
theorem john_four_can_locate_true_worship_beyond_either_named_place_without_eliminating_the_obligation_to_worship
    {P : Type}
    (worshiper : P)
    (owesWorship inSpirit boundToMountain boundToJerusalem : P → Prop)
    (moralDuty : owesWorship worshiper)
    (john : inSpirit worshiper)
    (change : ∀ p, inSpirit p → ¬ boundToMountain p ∧ ¬ boundToJerusalem p) :
    owesWorship worshiper ∧ ¬ boundToMountain worshiper ∧ ¬ boundToJerusalem worshiper := ⟨moralDuty,change worshiper john⟩

/-- I-II.108.3, arg. 4. The objector observes the difference between naming almsgiving, fasting and prayer and expressly listing every good work or temporal end. -/
theorem the_three_named_works_exclude_another_work_from_the_warning_only_if_exemplification_cannot_extend_to_a_class
    {W : Type}
    (service : W)
    (good named covered : W → Prop)
    (other : good service ∧ ¬ named service)
    (enumeration : ∀ w, covered w → named w) :
    good service ∧ ¬ covered service := ⟨other.1,fun h => other.2 (enumeration service h)⟩

/-- I-II.108.3, ad 4. Aquinas classifies self-discipline, service to the neighbor and worship under fasting, alms and prayer. Augustine’s analysis of Matthew 6 separates publicity and its motive. -/
theorem a_work_of_neighbor_love_can_fall_under_the_heading_of_almsgiving_and_its_public_performance_can_still_lack_the_intention_to_be_seen
    {W : Type}
    (service : W)
    (aidsNeighbor underAlms public seeksGlory : W → Prop)
    (charity : aidsNeighbor service)
    (grouping : ∀ w, aidsNeighbor w → underAlms w)
    (witness : public service ∧ ¬ seeksGlory service) :
    underAlms service ∧ (public service ∧ ¬ seeksGlory service) ∧ ¬ (∀ w, public w → seeksGlory w) := ⟨grouping service charity,witness,fun all => witness.2 (all service witness.1)⟩

/-- I-II.108.3, arg. 5. The objection reads Proverbs 6 as offering a natural model for meeting needs. A prohibition extending to every instance of such care would include that example. -/
theorem the_industrious_ant_in_proverbs_challenges_an_interpretation_that_forbids_all_provision
    {A : Type}
    (gathering : A)
    (naturalProvision unjustlyForbidden : A → Prop)
    (blanket : Prop)
    (proverbs : naturalProvision gathering)
    (prohibition : blanket → (∀ a, naturalProvision a → unjustlyForbidden a))
    (justice : ¬ unjustlyForbidden gathering) :
    ¬ blanket := fun h => justice (prohibition h gathering proverbs)

/-- I-II.108.3, ad 5. The four conditions are treating goods as the end, despairing of help, presuming to suffice alone, and bringing a future care into the wrong time. The example establishes that no blanket condemnation follows. -/
theorem providing_for_a_present_need_can_escape_each_of_the_four_disorders_of_temporal_care
    {A : Type}
    (presentCare : A)
    (needed finalEnd despairs presumes premature disordered : A → Prop)
    (provision : needed presentCare)
    (ordered : ¬ finalEnd presentCare ∧ ¬ despairs presentCare ∧ ¬ presumes presentCare ∧ ¬ premature presentCare)
    (cases : ∀ a, disordered a → finalEnd a ∨ despairs a ∨ presumes a ∨ premature a) :
    (needed presentCare ∧ ¬ disordered presentCare) ∧ ¬ (∀ a, needed a → disordered a) := by
  have n : ¬ disordered presentCare := by
    intro h
    rcases cases presentCare h with h | h | h | h
    · exact ordered.1 h
    · exact ordered.2.1 h
    · exact ordered.2.2.1 h
    · exact ordered.2.2.2 h
  exact ⟨⟨provision,n⟩, fun all => n (all presentCare provision)⟩

/-- I-II.108.3, arg. 6. The objection resists an unqualified reading of the prohibition of judgment by appealing to the exercise of justice in Psalm 93. -/
theorem a_ban_on_every_judgment_would_reach_the_act_of_justice_praised_in_the_psalm
    {A : Type}
    (verdict : A)
    (just assessment prohibited : A → Prop)
    (psalm : just verdict ∧ assessment verdict)
    (virtue : ∀ a, just a → ¬ prohibited a) :
    ¬ (∀ a, assessment a → prohibited a) := fun all => virtue verdict psalm.1 (all verdict psalm.2)

/-- I-II.108.3, ad 6. Aquinas reconciles the two sayings in Matthew 7 by specifying the quality of the judgment. The criteria of appropriate discernment remain premises. -/
theorem discernment_about_entrusting_what_is_holy_requires_a_judgment_while_rash_judgment_is_prohibited
    {A : Type}
    (discernment rashAct : A)
    (judicial rash prohibited : A → Prop)
    (disc : judicial discernment ∧ ¬ prohibited discernment)
    (rashness : rash rashAct)
    (restriction : ∀ a, rash a → prohibited a) :
    (judicial discernment ∧ prohibited rashAct) ∧ ¬ (∀ a, judicial a → prohibited a) := ⟨⟨disc.1,restriction rashAct rashness⟩,fun all => disc.2 (all discernment disc.1)⟩

/-- I-II.108.3, s. c.. Augustine, On the Sermon on the Mount I.1.1, identifies the teaching designated by these words at Matthew 7:24 and reads it as a comprehensive pattern of Christian conduct. -/
theorem augustines_appeal_to_these_words_identifies_the_sermon_whose_precepts_form_the_hearers_life
    {T P : Type}
    (sermon indicated : T)
    (hearer : P)
    (doesWords followsRule : P → T → Prop)
    (reference : indicated = sermon)
    (deed : doesWords hearer indicated)
    (pattern : ∀ p, doesWords p sermon → followsRule p sermon) :
    followsRule hearer sermon := pattern hearer (reference ▸ deed)

/-- I-II.108.3, co.. Aquinas follows the Sermon from the end of beatitude through will and intention, judgments concerning a neighbor, the petition for help, and practical discernment. The closing test makes action indispensable. -/
theorem hearing_professing_or_working_a_sign_can_leave_the_obedience_that_matthew_requires_unfulfilled
    {P : Type}
    (hearer : P)
    (hears professes worksSign performs fulfills : P → Prop)
    (hearing : hears hearer)
    (neglect : ¬ performs hearer)
    (rule : ∀ p, fulfills p → performs p)
    (externalEvidence : professes hearer ∧ worksSign hearer) :
    ¬ (∀ p, hears p → fulfills p) ∧ ¬ (∀ p, professes p ∧ worksSign p → fulfills p) := by
  have first := Aquinas.MoralGospelPrecepts.hearing_the_sermon_alone_falls_short_of_fulfilling_it hears performs fulfills hearer hearing neglect rule
  exact ⟨first,fun all => neglect (rule hearer (all hearer externalEvidence))⟩

/-- I-II.108.4, arg. 1. The objection argues from the variability of what aids a particular person to a limit on universal counsel. -/
theorem a_fixed_counsel_cannot_be_individually_suitable_to_everyone_if_two_hearers_differ_in_suitability
    {P : Type}
    (first second : P)
    (fit : P → Prop)
    (difference : fit first ∧ ¬ fit second) :
    (∃ p, fit p) ∧ ¬ (∀ p, fit p) := ⟨⟨first,difference.1⟩,fun all => difference.2 (all second)⟩

/-- I-II.108.4, ad 1. Matthew 19 qualifies the reception of poverty and continence by willingness and ability. First Corinthians 7:35 explains an intention to aid rather than coerce. -/
theorem the_invitation_if_you_wish_can_address_all_while_first_corinthians_denies_a_snare_for_the_unsuited_hearer
    {P : Type}
    (willing unwilling : P)
    (addressed fit undertakes : P → Prop)
    (offer : ∀ p, addressed p)
    (aptitude : fit willing ∧ ¬ fit unwilling)
    (acceptance : ∀ p, undertakes p → fit p) :
    (addressed willing ∧ addressed unwilling) ∧ ¬ undertakes unwilling ∧ ¬ (∀ p, addressed p → undertakes p) := by
  have n := fun (h : undertakes unwilling) => aptitude.2 (acceptance unwilling h)
  exact ⟨⟨offer willing,offer unwilling⟩,n,fun all => n (all unwilling (offer unwilling))⟩

/-- I-II.108.4, arg. 2. The objection starts from the absence of a fixed number of degrees of what is better. This captures its limit on a greatest particular, leaving the question of general types open. -/
theorem unbounded_particular_improvements_defeat_a_largest_particular_achievement_even_when_counsel_concerns_the_better
    {A : Type}
    (better : A → A → Prop)
    (advance : ∀ x, (∃ y, better y x)) :
    ¬ (∃ x, (∀ y, ¬ better y x)) := fun ⟨x,top⟩ => let ⟨y,h⟩ := advance x; top y h

/-- I-II.108.4, ad 2. The reply distinguishes individually variable better goods from determinate general kinds. Two different acts of generosity instantiate one heading. -/
theorem many_different_particular_renunciations_can_fall_under_one_determinate_general_counsel
    {A K : Type}
    (first second : A)
    (poverty : K)
    (kind : A → K)
    (acts : first ≠ second)
    (common : kind first = poverty ∧ kind second = poverty) :
    (kind first = kind second ∧ first ≠ second) ∧ ¬ (∀ x y, kind x = kind y → x = y) := by
  have k := common.1.trans common.2.symm
  exact ⟨⟨k,acts⟩,fun all => acts (all first second k)⟩

/-- I-II.108.4, arg. 3. The objection accepts obedience as belonging to perfection and treats its asserted silence in the Gospel as a counterexample. -/
theorem omitting_obedience_would_leave_one_perfection_uncounseled_if_only_an_explicitly_named_heading_counts
    {K : Type}
    (obedience : K)
    (perfection named : K → Prop)
    (kind : perfection obedience)
    (silence : ¬ named obedience) :
    ¬ (∀ k, perfection k → named k) := fun all => silence (all obedience kind)

/-- I-II.108.4, ad 3. The invitation in Matthew 19:21 is interpreted through the voice and following of the sheep in John 10. Reading following as obedient response is the explicit interpretive premise. -/
theorem hearing_the_shepherd_and_following_him_supplies_the_obedient_dimension_of_follow_me
    {P : Type}
    (disciple : P)
    (follows hears respondsInObedience : P → Prop)
    (invitation : follows disciple)
    (voice : hears disciple)
    (interpretation : ∀ p, follows p → hears p → respondsInObedience p) :
    follows disciple ∧ respondsInObedience disciple := ⟨invitation,interpretation disciple invitation voice⟩

/-- I-II.108.4, arg. 4. The objection cites enemy-love and the apostles’ mission rule. It tests whether all means of perfection can be classified solely as optional. -/
theorem a_single_duty_also_contributing_to_perfection_refutes_an_exhaustive_distribution_of_every_perfect_act_to_optional_counsel
    {A : Type}
    (love : A)
    (perfects necessary : A → Prop)
    (matthew : perfects love ∧ necessary love) :
    ¬ (∀ a, perfects a → ¬ necessary a) := fun all => all love matthew.1 matthew.2

/-- I-II.108.4, ad 4. The reply reads Matthew 5 and Luke 6 in terms of readiness and actual special benefit when no necessity occurs. The common-benefit result is a concrete case, with an additional scope premise concerning obligation. -/
theorem required_readiness_to_help_an_enemy_can_coexist_with_an_extraordinary_gift_remaining_optional_when_no_special_need_arises
    {P : Type}
    (enemy : P)
    (eligible hostile commonBenefit specialGift mustOfferSpecial ready : P → Prop)
    (entitled : eligible enemy)
    (opposition : hostile enemy)
    (ordinary : ∀ p, eligible p → commonBenefit p)
    (noExtra : ¬ specialGift enemy)
    (prepared : ready enemy)
    (noSpecialNeed : ¬ mustOfferSpecial enemy) :
    (hostile enemy ∧ commonBenefit enemy ∧ ready enemy) ∧ (¬ specialGift enemy ∧ ¬ mustOfferSpecial enemy) ∧ ¬ (∀ p, ready p → mustOfferSpecial p) := by
  have ordinaryCase := Aquinas.MercyFellowshipAndKindsOfLoveDisputed.including_an_enemy_in_common_benefits_is_consistent_with_having_no_extraordinary_private_gift_for_them eligible hostile commonBenefit specialGift enemy entitled opposition ordinary noExtra
  exact ⟨⟨ordinaryCase.1,ordinaryCase.2.1,prepared⟩,⟨ordinaryCase.2.2,noSpecialNeed⟩,fun all => noSpecialNeed (all enemy prepared)⟩

/-- I-II.108.4, s. c.. The argument combines Proverbs 27 on the counsel of a friend with Christ’s wisdom and friendship. The comparison of the degree of utility requires a further comparative premise. -/
theorem proverbs_on_a_wise_friends_counsel_applies_to_christ_under_two_distinct_personal_predicates
    {P C : Type}
    (christ : P)
    (advice : C)
    (wise friend : P → Prop)
    (gives : P → C → Prop)
    (helpful : C → Prop)
    (person : wise christ ∧ friend christ)
    (offered : gives christ advice)
    (proverbs : ∀ p c, wise p → friend p → gives p c → helpful c) :
    helpful advice := proverbs christ advice person.1 person.2 offered

/-- I-II.108.4, co.. Aquinas gives three objects of renunciation and then particular examples. A counterexample to the necessity of complete renunciation combines with the earlier rule for counsels. -/
theorem using_temporal_goods_without_making_them_ones_end_can_leave_total_renunciation_a_counsel_rather_than_a_condition_of_beatitude
    {A P : Type}
    (renunciation : A)
    (user : P)
    (expedites obligatory counsel : A → Prop)
    (attainsEnd hasRenounced : P → Prop)
    (benefit : expedites renunciation)
    (ordinaryLife : attainsEnd user ∧ ¬ hasRenounced user)
    (meaning : obligatory renunciation → (∀ p, attainsEnd p → hasRenounced p))
    (criterion : ∀ a, expedites a → ¬ obligatory a → counsel a) :
    (counsel renunciation ∧ ¬ obligatory renunciation) ∧ ¬ (∀ p, attainsEnd p → hasRenounced p) := by
  have counter := fun (all : ∀ p, attainsEnd p → hasRenounced p) => ordinaryLife.2 (all user ordinaryLife.1)
  have optional := fun h => counter (meaning h)
  exact ⟨Aquinas.MoralGospelPrecepts.evangelical_counsel_respects_the_distinction_from_necessity expedites obligatory counsel renunciation benefit optional criterion,counter⟩

end Aquinas.PreparationOfTheHeartAndTheScopeOfEvangelicalCounsel
