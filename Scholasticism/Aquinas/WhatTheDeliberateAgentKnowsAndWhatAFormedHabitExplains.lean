import Scholasticism.Lombard.CountingFaultsAndFinalImpenitenceArguments
import Scholasticism.Lombard.PrideAndInitialKnowledgeArguments
import Scholasticism.Aquinas.TheThreeGroundsForComparingMaliceAndPassion

namespace Aquinas.WhatTheDeliberateAgentKnowsAndWhatAFormedHabitExplains

/-- I-II.78.1, ad 1. Lombard II.22 c.4 answers the threefold division attributed to Isidore by distinguishing Eve’s judgment about the promise from her knowledge of the command. Aquinas further distinguishes the practical judgment that the loss is not worth accepting for the gain. -/
theorem deception_about_the_promised_gain_can_coexist_with_knowledge_of_the_precept_and_does_not_excuse_ignorance_of_that_precept
    {P C : Type}
    (chooser : P)
    (precept promise : C)
    (knows misjudges excusedForIgnorance : P → C → Prop)
    (prefersGain acceptsLoss : P → Prop)
    (known : knows chooser precept)
    (error : misjudges chooser promise)
    (ground : ∀ p q, excusedForIgnorance p q → ¬ knows p q)
    (ranking : prefersGain chooser)
    (choice : ∀ p, prefersGain p → acceptsLoss p) :
    (misjudges chooser promise ∧ knows chooser precept ∧ ¬ excusedForIgnorance chooser precept) ∧ acceptsLoss chooser ∧ ¬ (∀ p, acceptsLoss p → ¬ knows p precept) := by
  have h := Lombard.a_known_precept_blocks_an_excuse_for_ignorance_of_that_precept chooser precept promise knows misjudges excusedForIgnorance known error ground
  have loss := choice _ ranking
  exact ⟨⟨h.1,known,h.2⟩,loss,fun all => all _ loss known⟩

/-- I-II.78.1, s. c.. Job 34:26 presents the case where others can see; Aquinas also reads this situation as access to guidance. His judgment of deliberate ignorance depends on rejection where the means of knowing are available. Public visibility alone cannot establish willful refusal. -/
theorem a_publicly_manifest_failure_need_not_yet_be_a_deliberate_refusal_to_learn_in_elihus_charge
    {P : Type}
    (refusing willing : P)
    (seenByOthers couldLearn rejectsGuidance seeksGuidance affectedIgnorance : P → Prop)
    (visible : seenByOthers refusing ∧ seenByOthers willing)
    (means : couldLearn refusing ∧ couldLearn willing)
    (conduct : rejectsGuidance refusing ∧ seeksGuidance willing)
    (conflict : ∀ p, seeksGuidance p → ¬ rejectsGuidance p)
    (criterion : ∀ p, affectedIgnorance p ↔ couldLearn p ∧ rejectsGuidance p) :
    (seenByOthers refusing ∧ affectedIgnorance refusing) ∧ (seenByOthers willing ∧ ¬ affectedIgnorance willing) ∧ ¬ (∀ p, seenByOthers p → affectedIgnorance p) := by
  have a := (criterion _).2 ⟨means.1,conduct.1⟩
  have n := fun h => conflict _ conduct.2 ((criterion _).1 h).2
  exact ⟨⟨visible.1,a⟩,⟨visible.2,n⟩,fun all => n (all _ visible.2)⟩

/-- I-II.78.1, ad 3. The reply distinguishes an interior choice and a subsequent exterior act and allows a later fault to have an earlier fault as its cause. When earlier causal steps decrease a natural rank, a nonempty history contains a fault without an earlier faulty cause in that history. Finiteness is a stated sufficient hypothesis for the formal argument. -/
theorem a_finite_history_of_culpable_antecedents_contains_a_fault_without_an_earlier_culpable_antecedent
    {E : Type}
    (starting : E)
    (rank : E → Nat)
    (fault : E → Prop)
    (causes : E → E → Prop)
    (actual : fault starting)
    (order : ∀ a e, fault a → fault e → causes a e → rank a < rank e) :
    ∃ e, fault e ∧ ¬ (∃ a, fault a ∧ causes a e) := by
  classical
  have descend : ∀ n, ∀ e, rank e = n → fault e → ∃ c, fault c ∧ ¬ (∃ a, fault a ∧ causes a c) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e eq he
      by_cases earlier : ∃ a, fault a ∧ causes a e
      · obtain ⟨a,ha,link⟩ := earlier
        exact ih (rank a) (eq ▸ order _ _ ha he link) a rfl ha
      · exact ⟨e,he,earlier⟩
  exact descend _ starting rfl actual

/-- I-II.78.2, ad 2. In Ethics II.4 a prompt can produce a correct form before the learner can produce it from the art. Ethical virtue introduces the further conditions of choice for its own sake and a stable disposition. Similar results do not imply the same state of agent. -/
theorem aristotles_learner_can_produce_a_grammatical_result_before_possessing_the_knowledge_that_accounts_for_the_grammarians_work
    {E : Type}
    (prompted skilled : E)
    (correct informed followsPrompt fromArt : E → Prop)
    (learner : followsPrompt prompted ∧ ¬ informed prompted)
    (lesson : ∀ e, followsPrompt e → correct e)
    (grammarian : correct skilled ∧ informed skilled)
    (exercise : ∀ e, fromArt e ↔ correct e ∧ informed e) :
    (correct prompted ∧ ¬ fromArt prompted) ∧ fromArt skilled ∧ ¬ (∀ e, correct e → fromArt e) := by
  have c := lesson _ learner.1
  have n := fun h => learner.2 ((exercise _).1 h).2
  exact ⟨⟨c,n⟩,(exercise _).2 grammarian,fun all => n (all _ c)⟩

/-- I-II.78.2, arg. 3. Ethics IX.4 depicts the agent later wishing the earlier pleasure had not delighted him. Aquinas also allows regret about an inconvenient effect. The latter need not have the change in appraisal found in the former. -/
theorem regret_for_the_earlier_pleasure_in_aristotle_is_stronger_than_regret_only_for_its_unwelcome_consequence
    {P : Type}
    (reconsidering calculating : P)
    (enjoyed regretsPleasure regretsCost nowApproves : P → Prop)
    (first : enjoyed reconsidering ∧ regretsPleasure reconsidering)
    (second : enjoyed calculating ∧ regretsCost calculating ∧ nowApproves calculating)
    (reversal : ∀ p, regretsPleasure p → ¬ nowApproves p) :
    (enjoyed reconsidering ∧ ¬ nowApproves reconsidering) ∧ (regretsCost calculating ∧ ¬ regretsPleasure calculating) ∧ reconsidering ≠ calculating ∧ ¬ (∀ p, regretsCost p → regretsPleasure p) := by
  have a := reversal _ first.2
  have n := fun h => reversal _ h second.2.2
  exact ⟨⟨first.1,a⟩,⟨second.2.1,n⟩,fun eq => a (eq.symm ▸ second.2.2),fun all => n (all _ second.2.1)⟩

/-- I-II.78.3, arg. 2. Origen illustrates the gradual defection of I.3.8 with the geometer or physician in I.4.1. A practitioner can forget one result while retaining another and recover the former before the rest are lost. This establishes a stage between complete proficiency and complete loss. -/
theorem the_geometer_who_restores_a_recent_loss_of_learning_need_never_reach_total_forgetfulness
    {T K : Type}
    (earlier lapse restored : T)
    (forgotten retained : K)
    (remembers : T → K → Prop)
    (prior : ∀ k, remembers earlier k)
    (slips : ¬ remembers lapse forgotten ∧ remembers lapse retained)
    (returnToStudy : remembers restored forgotten ∧ remembers restored retained) :
    ((∃ k, ¬ remembers lapse k) ∧ (∃ k, remembers lapse k)) ∧ (earlier ≠ lapse ∧ lapse ≠ restored ∧ forgotten ≠ retained) ∧ ¬ (∀ t, (∃ k, ¬ remembers t k) → ∀ k, ¬ remembers t k) := by
  exact ⟨⟨⟨forgotten,slips.1⟩,⟨retained,slips.2⟩⟩,⟨fun eq => slips.1 (eq ▸ prior forgotten),fun eq => slips.1 (eq.symm ▸ returnToStudy.1),fun eq => slips.1 (eq.symm ▸ slips.2)⟩,fun all => all lapse ⟨forgotten,slips.1⟩ retained slips.2⟩

/-- I-II.78.3, co.. The Master contrasts despair of pardon and persistence in expectation of impunity. Aquinas adds a condition about which prospect had restrained the particular person. On that premise the respective losses of hope and fear remove the restraint in two agents with opposite expectations. -/
theorem losing_a_restraint_from_hope_and_losing_a_restraint_from_fear_can_have_the_same_practical_effect_with_opposed_expectations_of_pardon
    {P : Type}
    (despairing presuming : P)
    (requests trusts persists repents expectsImpunity restrained : P → Prop)
    (despair : ¬ trusts despairing)
    (turning : ∀ p, repents p → requests p)
    (expectation : ∀ p, requests p → trusts p)
    (presumption : expectsImpunity presuming ∧ persists presuming)
    (confidence : ∀ p, expectsImpunity p → trusts p)
    (firm : ∀ p, persists p → ¬ repents p)
    (dependedOnHope : restrained despairing → trusts despairing)
    (dependedOnFear : restrained presuming → ¬ expectsImpunity presuming) :
    (¬ restrained despairing ∧ ¬ trusts despairing ∧ ¬ repents despairing) ∧ (¬ restrained presuming ∧ trusts presuming ∧ ¬ repents presuming) ∧ despairing ≠ presuming := by
  have h := Lombard.despair_and_presumptuous_persistence_can_both_block_repentance_for_opposed_reasons despairing presuming requests trusts persists repents expectsImpunity despair turning expectation presumption confidence firm
  exact ⟨⟨fun r => despair (dependedOnHope r),despair,h.1.2⟩,⟨fun r => dependedOnFear r presumption.1,h.2.1⟩,h.2.2.1⟩

/-- I-II.78.3, ad 1. Ethics V.9 distinguishes naming familiar remedies from using one for the appropriate patient at the appropriate time. One can perform the external act without the rule of practice of the trained agent. Aquinas identifies comparable added conditions in acting in the manner of an unjust person. -/
theorem knowing_a_remedys_name_and_performing_the_material_action_do_not_suffice_for_the_physicians_manner_of_acting
    {P : Type}
    (casual trained : P)
    (knowsName applies qualifiedForCase actsFromArt : P → Prop)
    (cases : (knowsName casual ∧ applies casual ∧ ¬ qualifiedForCase casual) ∧ (knowsName trained ∧ applies trained ∧ qualifiedForCase trained))
    (standard : ∀ p, actsFromArt p ↔ applies p ∧ qualifiedForCase p) :
    (knowsName casual ∧ applies casual ∧ ¬ actsFromArt casual) ∧ actsFromArt trained ∧ ¬ (∀ p, knowsName p → applies p → actsFromArt p) := by
  have n := fun h => cases.1.2.2 ((standard _).1 h).2
  exact ⟨⟨cases.1.1,cases.1.2.1,n⟩,(standard _).2 cases.2.2,fun all => n (all _ cases.1.1 cases.1.2.1)⟩

/-- I-II.78.4, s. c.. Gregory reads Job 34:27 through Paul’s ignorance, Peter’s denial in weakness and the response to a teacher seen and hated in John 15. Peter retains inward faith under an outward failure. Failure alone cannot establish the hostility in the third case. -/
theorem gregorys_peter_and_the_hearers_who_hate_the_teacher_differ_on_their_inward_attachment_despite_both_failing_to_follow
    {P : Type}
    (peter opponents : P)
    (fails retainsFaith hatesTeacher rejectsWhatHeKnows : P → Prop)
    (denial : fails peter ∧ retainsFaith peter)
    (hostility : fails opponents ∧ hatesTeacher opponents)
    (incompatibility : ∀ p, retainsFaith p → ¬ hatesTeacher p)
    (deliberate : ∀ p, hatesTeacher p → rejectsWhatHeKnows p) :
    (fails peter ∧ ¬ hatesTeacher peter) ∧ (fails opponents ∧ rejectsWhatHeKnows opponents) ∧ peter ≠ opponents ∧ ¬ (∀ p, fails p → hatesTeacher p) := by
  have n := incompatibility _ denial.2
  exact ⟨⟨denial.1,n⟩,⟨hostility.1,deliberate _ hostility.2⟩,fun eq => n (eq.symm ▸ hostility.2),fun all => n (all _ denial.1)⟩

/-- I-II.78.4, co.. Aristotle compares incontinence to a community with good laws that goes without using them and vice to one that acts by its bad laws. The analogy explains why the end itself remains a principle of correction in only one of the two examples. -/
theorem a_community_that_has_a_good_law_but_fails_to_apply_it_differs_from_one_whose_rules_are_corrupt_before_any_application
    {C : Type}
    (inactive illRuled : C)
    (soundRule appliesRule actsWell : C → Prop)
    (first : soundRule inactive ∧ ¬ appliesRule inactive)
    (second : ¬ soundRule illRuled ∧ appliesRule illRuled)
    (administration : ∀ c, actsWell c → soundRule c ∧ appliesRule c) :
    (¬ actsWell inactive ∧ ¬ actsWell illRuled) ∧ (soundRule inactive ∧ ¬ soundRule illRuled) ∧ inactive ≠ illRuled ∧ ¬ (∀ c, ¬ actsWell c → ¬ soundRule c) := by
  have n := fun h => first.2 ((administration _ h).2)
  have i := fun h => second.1 ((administration _ h).1)
  exact ⟨⟨n,i⟩,⟨first.1,second.1⟩,fun eq => second.1 (eq ▸ first.1),fun all => all _ n first.1⟩

/-- I-II.78.1, ad 3. In De malo III.12, reply to the third counterauthority, Aquinas qualifies the reasoning from envy. A prior fault can itself have arisen from weakness or passion. The fact that one offense caused another does not establish that deliberate malice was the initial source. -/
theorem a_fault_whose_earlier_culpable_cause_itself_began_in_passion_need_not_have_malice_as_its_first_principle
    {A : Type}
    (impulse first later : A)
    (fault : A → Prop)
    (causes : A → A → Prop)
    (startsInPassion startsInMalice : A → Prop)
    (sequence : causes impulse first ∧ causes first later)
    (kinds : ¬ fault impulse ∧ fault first ∧ fault later)
    (root : ∀ a, fault a → ¬ causes a first)
    (origin : startsInPassion later)
    (contrast : ∀ e, startsInPassion e → ¬ startsInMalice e) :
    (∃ x y, fault x ∧ fault y ∧ causes x y) ∧ (fault later ∧ (∃ x, fault x ∧ causes x later) ∧ ¬ startsInMalice later) ∧ ¬ (∀ y, fault y → (∃ x, fault x ∧ causes x y) → startsInMalice y) := by
  have chain := Aquinas.TheFourCausesAndTheMiddleFaultInGregory.a_first_fault_with_a_cause_other_than_fault_and_a_subsequent_fault_with_a_faulty_cause_can_both_occur impulse first later fault causes sequence kinds root
  have earlier : ∃ x, fault x ∧ causes x later := ⟨first,kinds.2.1,sequence.2⟩
  have n := contrast _ origin
  exact ⟨chain.1,⟨kinds.2.2,earlier,n⟩,fun all => n (all _ kinds.2.2 earlier)⟩

end Aquinas.WhatTheDeliberateAgentKnowsAndWhatAFormedHabitExplains
