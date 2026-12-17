import Scholasticism.Aquinas.FaithKnowledge

namespace Aquinas.FaithUnbelief

/-- II-II.10.1, co.. Resistance to a message requires its having been presented, so bare lack of faith before hearing cannot establish resistant unbelief. -/
theorem absence_before_preaching_does_not_imply_refusal
    {A : Type}
    (heard lacksFaith resists : A → Prop)
    (a : A)
    (beforePreaching : ¬ heard a)
    (ignorance : lacksFaith a)
    (refusal : ∀ x, resists x → heard x) :
    lacksFaith a ∧ ¬ resists a := ⟨ignorance, fun h => beforePreaching (refusal a h)⟩

/-- II-II.10.2, co.. The power eliciting dissent and the power moving it can be distinguished by their offices. -/
theorem dissent_has_distinguishable_proximate_and_moving_principles
    {P : Type}
    (elicitsDissent movesDissent : P → Prop)
    (intellect will : P)
    (elicitation : elicitsDissent intellect)
    (movement : movesDissent will)
    (distribution : ¬ elicitsDissent will) :
    intellect ≠ will ∧ movesDissent will := ⟨fun h => distribution (h ▸ elicitation), movement⟩

/-- II-II.10.3, co.. Misapprehending the very object by which one draws near to God yields the comparison with a fault in conduct that leaves this apprehension intact. -/
theorem loss_of_true_apprehension_increases_aversion
    {F : Type}
    (losesApprehension : F → Prop)
    (moreAverse graver : F → F → Prop)
    (refusal fault : F)
    (refusalLoss : losesApprehension refusal)
    (faultRetains : ¬ losesApprehension fault)
    (proximity : ∀ x y, losesApprehension x → ¬ losesApprehension y → moreAverse x y)
    (gravity : ∀ x y, moreAverse x y → graver x y) :
    graver refusal fault := gravity refusal fault (proximity refusal fault refusalLoss faultRetains)

/-- II-II.10.4, co.. A naturally good deed performed apart from unbelief as its end furnishes a counterexample to the claim that every act of the unbeliever is sinful. -/
theorem a_natural_good_deed_refutes_universal_corruption
    {D : Type}
    (performed naturallyGood sinful : D → Prop)
    (deed : D)
    (actuallyDone : performed deed)
    (naturallyRight : naturallyGood deed)
    (rightAct : ∀ d, naturallyGood d → ¬ sinful d) :
    ¬ (∀ d, performed d → sinful d) := fun h => rightAct deed naturallyRight (h deed actuallyDone)

/-- II-II.10.5, co.. Two distinct errors with the same relation to the rule show why counting material errors need not count formal kinds. -/
theorem different_errors_can_have_the_same_relation_to_faith
    {E R : Type}
    (relation : E → R)
    (first second : E)
    (differentErrors : first ≠ second)
    (sameRelation : relation first = relation second) :
    ¬ (∀ x y, relation x = relation y → x = y) := fun h => differentErrors (h first second sameRelation)

/-- II-II.10.6, co.. If a person rejects what that person formerly professed while another has never received it, a material tally equal in the two cases misses this difference. -/
theorem extent_of_material_error_does_not_measure_every_resistance
    {A M : Type}
    (professed : A → Prop)
    (materialTally : A → M)
    (former uninitiated : A)
    (priorProfession : professed former)
    (neverReceived : ¬ professed uninitiated)
    (equalTally : materialTally former = materialTally uninitiated) :
    ¬ (∀ x y, materialTally x = materialTally y → (professed x ↔ professed y)) := fun h => neverReceived ((h former uninitiated equalTally).mp priorProfession)

/-- II-II.10.7, co.. When an adequate teacher can answer a doubt that silence would leave unanswered, there is a learner for whom discussion offers help. -/
theorem instruction_can_answer_a_doubt_already_under_discussion
    {A Q : Type}
    (troubled helped : A → Q → Prop)
    (answerable : Q → Prop)
    (pupil : A)
    (doubt : Q)
    (hearsChallenge : troubled pupil doubt)
    (adequateTeacher : answerable doubt)
    (instruction : ∀ a q, troubled a q → answerable q → helped a q) :
    ∃ a, helped a doubt := ⟨pupil, instruction pupil doubt hearsChallenge adequateTeacher⟩

/-- II-II.10.8, co.. An act arising entirely from compulsion lacks the voluntary assent constitutive of believing. -/
theorem coercion_alone_cannot_produce_an_act_of_faith
    {A : Type}
    (coercedAlone voluntary believes : A → Prop)
    (act : A)
    (compulsion : coercedAlone act)
    (externalForce : ∀ x, coercedAlone x → ¬ voluntary x)
    (assent : ∀ x, believes x → voluntary x) :
    ¬ believes act := fun h => externalForce act compulsion (assent act h)

/-- II-II.10.9, co.. The first Corinthians distinction between insiders and outsiders leaves someone who never received the faith outside the ecclesial penal argument. -/
theorem prior_membership_limits_the_penal_argument
    {A : Type}
    (member subjectToSpiritualJudgment subjectToPenalExclusion : A → Prop)
    (a : A)
    (outsider : ¬ member a)
    (jurisdiction : ∀ x, subjectToSpiritualJudgment x → member x)
    (penalty : ∀ x, subjectToPenalExclusion x → subjectToSpiritualJudgment x) :
    ¬ subjectToPenalExclusion a := fun h => outsider (jurisdiction a (penalty a h))

/-- II-II.10.10, co.. Where a title rests on human right and that right survives a change of confession, a change of confession alone leaves the title in place. -/
theorem an_existing_title_can_survive_a_change_of_confession
    {T : Type}
    (humanGroundAfter validAfter : T → Prop)
    (title : T)
    (priorGroundPersists : humanGroundAfter title)
    (groundOfTitle : ∀ t, humanGroundAfter t → validAfter t) :
    ∃ t, validAfter t ∧ humanGroundAfter t := ⟨title, groundOfTitle title priorGroundPersists, priorGroundPersists⟩

/-- II-II.10.11, co.. The case for toleration includes the good of historical testimony when suppressing a practice would also suppress the testimony it bears. -/
theorem preventing_a_practice_can_remove_a_good_dependent_on_it
    {W : Type}
    (practice testimony : W → Prop)
    (state : W)
    (dependence : ∀ w, testimony w → practice w)
    (suppression : ¬ practice state) :
    ¬ testimony state := fun h => suppression (dependence state h)

/-- II-II.10.12, co.. A rule requiring parental authorization for the care of a child before the use of reason excludes baptism against the parents’ will under that rule. -/
theorem parental_care_constrains_baptism_before_the_use_of_reason
    {A : Type}
    (entrusted parentWills baptismInOrder : A → Prop)
    (child : A)
    (beforeReason : entrusted child)
    (parentsDecline : ¬ parentWills child)
    (care : ∀ x, entrusted x → baptismInOrder x → parentWills x) :
    ¬ baptismInOrder child := fun h => parentsDecline (care child beforeReason h)

end Aquinas.FaithUnbelief
