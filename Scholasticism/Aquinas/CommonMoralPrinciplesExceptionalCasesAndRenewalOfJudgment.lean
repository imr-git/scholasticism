import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Lombard.Providence
import Scholasticism.Aquinas.TheHabitOfPrinciplesAndTheManyPreceptsOfOnePracticalReason

namespace Aquinas.CommonMoralPrinciplesExceptionalCasesAndRenewalOfJudgment

/-- I-II.94.4, arg. 1. The objection combines Gratian’s description of natural right and Romans 10 on people who do not obey the Gospel. The implication from owning natural principles to obeying everything revealed is the premise at issue. -/
theorem not_obeying_the_gospel_excludes_possession_of_natural_law_only_if_everyone_with_natural_law_must_obey_the_gospel_as_a_whole
    {P : Type}
    (hearer : P)
    (hasNaturalLaw obeysGospel : P → Prop)
    (romans : ¬ obeysGospel hearer)
    (transfer : ∀ p, hasNaturalLaw p → obeysGospel p) :
    ¬ (∀ p, hasNaturalLaw p) := fun all => romans (transfer hearer (all hearer))

/-- I-II.94.4, ad 1. Aquinas uses Gratian’s immediately following reciprocity example. Natural precepts are taught in the Law and Gospel. Their inclusion permits revealed content surpassing natural reason. -/
theorem the_golden_rule_in_gratians_definition_exemplifies_natural_right_in_scripture_without_making_every_revealed_teaching_natural
    {T : Type}
    (reciprocity mystery : T)
    (natural revealed : T → Prop)
    (goldenRule : natural reciprocity)
    (completeness : ∀ t, natural t → revealed t)
    (supernatural : revealed mystery ∧ ¬ natural mystery) :
    (natural reciprocity ∧ revealed reciprocity) ∧ ¬ (∀ t, revealed t → natural t) := ⟨⟨goldenRule,completeness reciprocity goldenRule⟩,fun all => supernatural.2 (all mystery supernatural.1)⟩

/-- I-II.94.4, arg. 2. The objection appeals to Ethics V on differences in what is just. A rule with different practical verdicts at two places is a counterexample to unrestricted invariance. -/
theorem the_variability_of_a_just_determination_challenges_an_invariant_natural_law_only_if_every_just_determination_is_a_first_principle
    {C : Type}
    (first second : C)
    (justHere : C → Prop)
    (different : justHere first ∧ ¬ justHere second) :
    ¬ (∀ c d, justHere c → justHere d) := fun all => different.2 (all first second different.1)

/-- I-II.94.4, ad 2. Aquinas restricts the Aristotelian variation to conclusions from common principles. The central counterexample about a harmful return rules out universality of a particular conclusion. The same case remains under the general rule of acting rationally. -/
theorem an_exception_to_the_ordinary_rule_of_returning_a_deposit_leaves_the_requirement_of_rational_action_in_force
    {C : Type}
    (uncommon : C)
    (deposit harmful due subjectToReason : C → Prop)
    (entrusted : deposit uncommon)
    (danger : harmful uncommon)
    (measure : ∀ c, harmful c → ¬ due c)
    (commonRule : ∀ c, subjectToReason c) :
    subjectToReason uncommon ∧ ¬ (∀ c, deposit c → due c) := ⟨commonRule uncommon,Aquinas.MoralNaturalLaw.exception_to_returning_a_deposit_leaves_the_common_principle deposit harmful due uncommon entrusted danger measure⟩

/-- I-II.94.4, arg. 3. The objector contrasts people drawn to pleasure, honor or other objects. Deriving different normative standards requires treating the particular inclination as governing rather than governed. -/
theorem different_dominant_inclinations_generate_incompatible_standards_only_if_each_persons_strongest_inclination_sets_the_entire_standard
    {P G : Type}
    (first second : P)
    (inclination standard : P → G)
    (differs : inclination first ≠ inclination second)
    (identification : ∀ p, standard p = inclination p) :
    standard first ≠ standard second := fun e => differs ((identification first).symm.trans (e.trans (identification second)))

/-- I-II.94.4, ad 3. The reply appeals to reason’s governance of other powers. A common rule extends to inclinations associated with diverse goods. Its uniformity therefore allows diversity in what it has to regulate. -/
theorem diverse_inclinations_of_different_people_can_remain_under_one_requirement_of_rational_direction
    {P G : Type}
    (first second : P)
    (impulse : P → G)
    (regulatedByReason : P → G → Prop)
    (difference : impulse first ≠ impulse second)
    (common : ∀ p, regulatedByReason p (impulse p)) :
    (regulatedByReason first (impulse first) ∧ regulatedByReason second (impulse second)) ∧ first ≠ second := ⟨⟨common first,common second⟩,fun e => difference (congrArg impulse e)⟩

/-- I-II.94.4, s. c.. Isidore describes natural right as common to all nations. Applying the single stated criterion across communities establishes the cross-national scope of what he calls natural right. -/
theorem isidores_common_right_applies_the_same_natural_rule_across_two_nations_without_requiring_one_civic_enactment
    {N R : Type}
    (first second : N)
    (rule : R)
    (natural : R → Prop)
    (inForce : N → R → Prop)
    (right : natural rule)
    (isidore : ∀ n r, natural r → inForce n r) :
    inForce first rule ∧ inForce second rule := ⟨isidore first rule right,isidore second rule right⟩

/-- I-II.94.4, co.. Aquinas distinguishes truth of a moral judgment and recognition of its truth. The passage he cites from Caesar concerns outside the boundaries of a community. The testimony alone supports no conclusion about lack of disapproval everywhere. -/
theorem caesars_qualification_about_outside_the_community_restricts_the_historical_example_of_an_obscured_secondary_judgment
    {C : Type}
    (outside inside : C)
    (foreignContext disapproved wrongful : C → Prop)
    (contexts : foreignContext outside ∧ ¬ foreignContext inside)
    (caesar : ∀ c, foreignContext c → ¬ disapproved c)
    (moralJudgment : wrongful outside) :
    (wrongful outside ∧ ¬ disapproved outside) ∧ outside ≠ inside ∧ ¬ (∀ c, wrongful c → disapproved c) := by
  have miss := caesar outside contexts.1
  exact ⟨⟨moralJudgment,miss⟩,fun e => contexts.2 (e ▸ contexts.1),fun all => miss (all outside moralJudgment)⟩

/-- I-II.94.5, arg. 1. The objection takes the correction attributed to the law of the letter in Sirach 17 to alter the norm. The conclusion turns on which object undergoes the correction. -/
theorem the_gloss_on_sirachs_written_law_implies_a_change_in_natural_law_if_the_object_corrected_is_the_rule_itself
    {X : Type}
    (naturalLaw : X)
    (corrected changed : X → Prop)
    (gloss : corrected naturalLaw)
    (alteration : ∀ x, corrected x → changed x) :
    changed naturalLaw := alteration naturalLaw gloss

/-- I-II.94.5, ad 1. Aquinas offers supplementary teaching and the healing of corrupted judgment. A person may initially approve a wrong and afterwards judge differently while the normative verdict on that act persists. -/
theorem addition_of_written_instruction_and_correction_of_a_persons_error_are_two_distinct_ways_to_speak_of_repairing_natural_law
    {T A : Type}
    (before after : T)
    (deed : A)
    (approved wrong : T → A → Prop)
    (judgments : approved before deed ∧ ¬ approved after deed)
    (standard : ∀ t, wrong t deed) :
    (wrong before deed ∧ wrong after deed) ∧ before ≠ after ∧ ¬ (∀ t a, approved t a → ¬ wrong t a) := by
  exact ⟨⟨standard before,standard after⟩,fun e => judgments.2 (e ▸ judgments.1),fun all => all before deed judgments.1 (standard before)⟩

/-- I-II.94.5, arg. 2. The objector adduces Abraham, Israel’s departure and Hosea. Its claim to a changed prohibition requires a single moral description across exceptional and ordinary cases. The proof isolates the potential collision with a prohibition. -/
theorem the_scriptural_cases_would_exhibit_a_changed_precept_if_the_morally_defining_circumstances_were_identical_at_both_times
    {A : Type}
    (event : A)
    (forbidden prescribed : A → Prop)
    (description : forbidden event ∧ prescribed event) :
    ¬ (∀ a, prescribed a → ¬ forbidden a) := fun all => all event description.2 description.1

/-- I-II.94.5, ad 2. Lombard’s account of the Abraham narrative distinguishes the command from a decree of completion. On the separate Exodus example, Aquinas locates theft in taking against the owner’s will. The proof treats the stated divine title within his reading of the narrative. -/
theorem the_exceptional_biblical_narratives_require_distinguishing_the_command_from_its_completion_and_the_property_from_taking_without_the_owners_will
    {A : Type}
    (trial transfer : A)
    (commands decrees occurs consent theft : A → Prop)
    (test : commands trial)
    (spared : ¬ occurs trial)
    (efficacy : ∀ a, decrees a → occurs a)
    (authorization : consent transfer)
    (definitionOfTheft : ∀ a, theft a → ¬ consent a) :
    (∃ a, commands a ∧ ¬ decrees a) ∧ (consent transfer ∧ ¬ theft transfer) ∧ ¬ (∀ a, commands a → decrees a) := by
  have genesis := Lombard.command_to_abraham_is_not_a_decree_of_completion trial commands decrees occurs test spared efficacy
  exact ⟨genesis.1,⟨authorization,fun h => definitionOfTheft transfer h authorization⟩,genesis.2⟩

/-- I-II.94.5, arg. 3. Isidore’s common possession and common liberty are appealed to as natural right. The objection treats an original state as if its maintenance had been affirmatively commanded. -/
theorem legal_division_of_property_challenges_common_possession_as_an_unchangeable_precept_only_if_the_original_common_condition_commanded_its_permanence
    {T : Type}
    (earlier later : T)
    (commonPossession : T → Prop)
    (change : commonPossession earlier ∧ ¬ commonPossession later) :
    ¬ (∀ s t, commonPossession s → commonPossession t) := fun all => change.2 (all earlier later change.1)

/-- I-II.94.5, ad 3. Aquinas compares the absence of clothing by nature with human invention. It illustrates how a natural starting position differs from a positive prohibition. His treatment also applies the distinction historically to property and servitude. -/
theorem the_invention_of_clothing_shows_why_natures_not_introducing_a_determination_does_not_make_introducing_it_a_violation
    {X : Type}
    (clothing : X)
    (givenByNature introduced forbidden : X → Prop)
    (art : introduced clothing ∧ ¬ givenByNature clothing)
    (admissible : ¬ forbidden clothing) :
    (introduced clothing ∧ ¬ givenByNature clothing) ∧ ¬ (∀ x, ¬ givenByNature x → forbidden x) := ⟨art,fun all => admissible (all clothing art.2)⟩

/-- I-II.94.5, s. c.. Gratian distinguishes the temporal priority and the continuing stability of natural right. The deduction follows the same norm from its presence at the beginning to its force at a later time. -/
theorem gratians_claim_of_immutability_preserves_the_same_natural_right_across_a_later_time
    {T N : Type}
    (beginning later : T)
    (norm : N)
    (natural : N → Prop)
    (inForce : T → N → Prop)
    (first : inForce beginning norm)
    (nature : natural norm)
    (stability : ∀ n t, natural n → inForce beginning n → inForce t n) :
    inForce beginning norm ∧ inForce later norm := ⟨first,stability norm later nature first⟩

/-- I-II.94.6, arg. 1. The gloss on Romans 2 speaks of guilt erasing and grace reinscribing a law of justice. The objection identifies the content in question with natural law and infers its erasure. Extending that result to every first principle requires a further claim. -/
theorem the_pauline_gloss_on_a_law_rewritten_by_grace_supports_the_possibility_of_erasure_for_the_content_it_says_had_been_erased
    {N : Type}
    (rule : N)
    (erased reinscribed natural : N → Prop)
    (gloss : erased rule ∧ reinscribed rule)
    (reading : natural rule) :
    (∃ n, natural n ∧ erased n) ∧ (∃ n, erased n ∧ reinscribed n) := ⟨⟨rule,reading,gloss.1⟩,⟨rule,gloss⟩⟩

/-- I-II.94.6, ad 1. The reply’s distinction between universal and particular is compared with the two cases in Lombard’s commentary on Romans 2. The agent’s acknowledged wrong and liability coexist with an unreformed choice. In the salvific reading the other agent has aid and faith. The example does not classify every secondary precept. -/
theorem a_failed_application_by_one_who_knows_the_wrong_and_a_renewed_agent_with_faith_distinguish_particular_failure_from_total_erasure
    {C A : Type}
    (wrong right : C)
    (good evil : A)
    (chosen : C → A)
    (judgesGood judgesEvil : C → A → Prop)
    (aided written liable saved faith : C → Prop)
    (discerns : ∀ c, judgesGood c good ∧ judgesEvil c evil)
    (opposed : ∀ c a, judgesEvil c a → ¬ judgesGood c a)
    (wrongChoice : chosen wrong = evil)
    (rightChoice : chosen right = good)
    (requiresAid : ∀ c, chosen c = good → aided c)
    (noWritten : ¬ written wrong)
    (responsible : ∀ c, judgesEvil c (chosen c) → liable c)
    (salvation : saved right)
    (renewal : ∀ c, saved c → aided c ∧ faith c) :
    (judgesGood wrong good ∧ judgesEvil wrong (chosen wrong) ∧ liable wrong ∧ ¬ written wrong) ∧ (chosen right = good ∧ aided right ∧ faith right) ∧ chosen wrong ≠ good := by
  have cases := Lombard.the_absence_of_the_written_law_does_not_excuse_a_recognized_wrong_or_supply_the_grace_and_faith_of_the_salvific_reading wrong right good evil chosen judgesGood judgesEvil aided written liable saved faith discerns opposed wrongChoice rightChoice requiresAid noWritten responsible salvation renewal
  have recognized := (discerns wrong).1
  have fails : chosen wrong ≠ good := fun e => opposed wrong good (e ▸ cases.1.1) recognized
  exact ⟨⟨recognized,cases.1⟩,cases.2.1,fails⟩

/-- I-II.94.6, arg. 2. The objection takes the more efficacious law of grace as easier to retain than a natural principle. The proposed comparison thus needs a link between causal efficacy and stability. -/
theorem the_loss_of_grace_implies_loss_of_natural_principles_only_if_greater_efficacy_entails_greater_permanence
    {R : Type}
    (grace nature : R)
    (moreEffective : R → R → Prop)
    (lost : R → Prop)
    (ranking : moreEffective grace nature)
    (fault : lost grace)
    (transfer : ∀ a b, moreEffective a b → lost a → lost b) :
    lost nature := transfer grace nature ranking fault

/-- I-II.94.6, ad 2. Aquinas appeals to the more essential relation of nature to the person. Ranking by efficacy therefore cannot automatically rank what survives a fault. -/
theorem grace_can_be_more_efficacious_and_a_natural_principle_more_permanent_because_essentiality_and_efficacy_measure_different_things
    {R : Type}
    (grace nature : R)
    (moreEffective : R → R → Prop)
    (essential lost : R → Prop)
    (ranking : moreEffective grace nature)
    (createdRoot : essential nature)
    (permanence : ∀ r, essential r → ¬ lost r)
    (fault : lost grace) :
    (moreEffective grace nature ∧ lost grace ∧ ¬ lost nature) ∧ ¬ (∀ a b, moreEffective a b → lost a → lost b) := by
  have n := permanence nature createdRoot
  exact ⟨⟨ranking,fault,n⟩,fun all => n (all grace nature ranking fault)⟩

/-- I-II.94.6, arg. 3. The objector uses positive legal judgments against natural law. An unjust enactment witnesses an error of judgment about that act. Total loss of every principle would require additional evidence. -/
theorem a_statute_proclaiming_a_wrong_as_just_establishes_a_discrepancy_in_the_legislators_judgment
    {A : Type}
    (act : A)
    (deemedJust naturallyJust : A → Prop)
    (statute : deemedJust act)
    (wrong : ¬ naturallyJust act) :
    ¬ (∀ a, deemedJust a → naturallyJust a) := fun all => wrong (all act statute)

/-- I-II.94.6, ad 3. Aquinas locates the inconsistent statutes at the level of secondary conclusions. One retained first principle and one rejected derivative precept are enough to distinguish the legislator’s error from wholesale erasure. -/
theorem an_unjust_statute_opposed_to_a_secondary_precept_can_coexist_with_retention_of_the_common_principle
    {N : Type}
    (first secondary : N)
    (recognized natural : N → Prop)
    (root : recognized first ∧ natural first)
    (failure : ¬ recognized secondary ∧ natural secondary) :
    (∃ n, natural n ∧ ¬ recognized n) ∧ (∃ n, natural n ∧ recognized n) ∧ first ≠ secondary := ⟨⟨secondary,failure.2,failure.1⟩,⟨first,root.2,root.1⟩,fun e => failure.1 (e ▸ root.1)⟩

/-- I-II.94.6, s. c.. The Confessions locates the unerasable rule in a reciprocal test. The wrongdoer’s own grievance can display the continued norm. Aquinas applies Augustine’s claim to first natural principles. -/
theorem the_thief_who_objects_to_being_robbed_exhibits_recognition_of_a_norm_even_while_his_own_deed_violates_it
    {P : Type}
    (thief : P)
    (violates objectsWhenVictim recognizes : P → Prop)
    (theft : violates thief)
    (grievance : objectsWhenVictim thief)
    (reciprocity : ∀ p, objectsWhenVictim p → recognizes p) :
    (violates thief ∧ recognizes thief) ∧ ¬ (∀ p, violates p → ¬ recognizes p) := by
  have h := reciprocity thief grievance
  exact ⟨⟨theft,h⟩,fun all => all thief theft h⟩

end Aquinas.CommonMoralPrinciplesExceptionalCasesAndRenewalOfJudgment
