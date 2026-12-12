import Scholasticism.Aquinas.MoralVirtueSubjects
import Scholasticism.Aquinas.FaithAsVirtue

namespace Aquinas.TheGrammariansErrorAndTheBelieversAssent

inductive Utterance where | correct | barbarism | solecism deriving DecidableEq

/-- Hold the art fixed through three performances. Two kinds of error
witness the failure of an inference from command of grammar to its use. -/
theorem a_trained_grammarian_can_commit_two_different_errors_without_losing_the_art :
    let trained := fun _ : Utterance => True
    let wellSpoken := fun u : Utterance => u = .correct
    (∀ u, trained u) ∧ wellSpoken .correct ∧
    ¬ wellSpoken .barbarism ∧ ¬ wellSpoken .solecism ∧
    Utterance.barbarism ≠ .solecism ∧ ¬ (∀ u, trained u → wellSpoken u) := by
  have counter := MoralVirtueSubjects.skill_grants_ability_without_guaranteeing_good_use
    (fun _ : Utterance => True) (fun _ => True) (fun u => u = .correct)
    .solecism trivial (fun _ h => h) (by decide)
  exact ⟨fun _ => trivial,rfl,by decide,by decide,by decide,counter.2⟩

/-- The logical test for securing use is stronger than the test for granting
a capacity. Assessment is limited to occasions on which the habit is exercised. -/
theorem securing_right_use_entails_capacity_while_a_misused_art_meets_only_the_weaker_test
    {T : Type} (actsFromJustice usesArt capable right : T → Prop) (payment error : T)
    (exercise : ∀ t, right t → capable t)
    (justUse : ∀ t, actsFromJustice t → right t) (paid : actsFromJustice payment)
    (training : ∀ t, usesArt t → capable t) (misuse : usesArt error ∧ ¬ right error) :
    (∀ t, actsFromJustice t → capable t) ∧
    (right payment ∧ capable payment) ∧
    (capable error ∧ ¬ right error) ∧ payment ≠ error ∧
    ¬ (∀ t, usesArt t → right t) := by
  have paidRight := justUse payment paid
  exact ⟨fun t h => exercise t (justUse t h),⟨paidRight,exercise payment paidRight⟩,
    ⟨training error misuse.1,misuse.2⟩,fun eq => misuse.2 (eq ▸ paidRight),
    fun use => misuse.2 (use error misuse.1)⟩

inductive Operation where | loving | assenting deriving DecidableEq

/-- Willing can supply the condition for an assent whose immediate act is
intellectual. Dependence on the affection does not identify the operations. -/
theorem even_when_every_good_exercise_depends_on_love_assenting_can_remain_another_operation :
    let requiresLove := fun _ : Operation => True
    (∀ x, requiresLove x) ∧ requiresLove .assenting ∧ Operation.assenting ≠ .loving ∧
    ¬ (∀ x, requiresLove x → x = .loving) := by
  exact ⟨fun _ => trivial,trivial,by decide,fun all => (by decide : Operation.assenting ≠ .loving) (all .assenting trivial)⟩

/-- A true judgment reaches the end proper to this exercise of intellect.
The inference to the agent's goodness in every respect fails if a capable
but unjust person knows the truth. -/
theorem truth_can_be_the_good_of_intellect_without_making_every_knower_a_good_person
    {P : Type} (knows reachesEnd goodExercise goodPerson : P → Prop) (unjustKnower : P)
    (truth : ∀ p, knows p → reachesEnd p) (finality : ∀ p, reachesEnd p → goodExercise p)
    (instanceOfKnowledge : knows unjustKnower) (unjust : ¬ goodPerson unjustKnower) :
    (∀ p, knows p → goodExercise p) ∧ goodExercise unjustKnower ∧
    ¬ (∀ p, goodExercise p → goodPerson p) := by
  have good := finality unjustKnower (truth unjustKnower instanceOfKnowledge)
  exact ⟨fun p h => finality p (truth p h),good,fun h => unjust (h unjustKnower good)⟩

/-- The command issuing from will and the assent elicited by intellect
belong to the one act of believing under distinct relations. -/
theorem voluntary_assent_assigns_faith_an_intellectual_subject_and_preserves_the_distinct_command
    {H P : Type} (subject elicits commands : H → P) (faith : H) (intellect will : P)
    (assent : elicits faith = intellect) (seat : ∀ h, subject h = elicits h)
    (voluntary : commands faith = will) (distinct : intellect ≠ will) :
    subject faith = intellect ∧ commands faith = will ∧ subject faith ≠ commands faith := by
  have cognitive := FaithAsVirtue.the_immediate_subject_of_faith_is_the_intellect subject elicits faith intellect assent seat
  exact ⟨cognitive,voluntary,fun h => distinct (cognitive.symm.trans (h.trans voluntary))⟩

inductive Power where | speculative | practical | agentIntellect | rightWill deriving DecidableEq
inductive Habit where | science | prudence deriving DecidableEq

def subject : Habit → Power | .science => .speculative | .prudence => .practical
def sourceOfPrinciples : Habit → Power | .science => .agentIntellect | .prudence => .rightWill

/-- Two instances of an analogy preserve the distinction of subject and
principle. Interchanging their principles falsifies each instance. -/
theorem the_analogy_of_science_and_prudence_preserves_the_order_and_distinguishes_their_principles :
    (∀ h, subject h ≠ sourceOfPrinciples h) ∧
    (sourceOfPrinciples .science ≠ sourceOfPrinciples .prudence) ∧
    (subject .prudence = .practical ∧ sourceOfPrinciples .prudence = .rightWill) ∧
    (subject .science = .speculative ∧ sourceOfPrinciples .science = .agentIntellect) := by
  exact ⟨fun h => by cases h <;> decide,by decide,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

end Aquinas.TheGrammariansErrorAndTheBelieversAssent
