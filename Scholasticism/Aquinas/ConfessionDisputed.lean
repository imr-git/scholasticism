import Scholasticism.Aquinas.FaithAndMeritDisputed
import Scholasticism.Aquinas.FaithConfession

namespace Aquinas.ConfessionDisputed

/-- II-II.3.1, arg. 1. The objection treats confession as one act belonging exclusively to penance. -/
theorem an_exclusive_assignment_of_all_confession_to_penance_would_exclude_faith
    {A : Type}
    (confession belongsToPenance belongsToFaith : A → Prop)
    (oneSense : ∀ a, confession a → belongsToPenance a)
    (exclusive : ∀ a, belongsToPenance a → ¬ belongsToFaith a) :
    ∀ a, confession a → ¬ belongsToFaith a := fun a h => exclusive a (oneSense a h)

/-- II-II.3.1, arg. 2. The objection invokes Paul’s request for boldness in Ephesians and classifies overcoming fear as an exercise of courage. -/
theorem resistance_to_fear_explains_why_courage_is_involved_in_confession
    {A : Type}
    (perseveresDespiteFear exercisesCourage professes : A → Prop)
    (witness : A)
    (confession : professes witness)
    (opposition : perseveresDespiteFear witness)
    (courage : ∀ a, perseveresDespiteFear a → exercisesCourage a) :
    ∃ a, professes a ∧ exercisesCourage a := ⟨witness, confession, courage witness opposition⟩

/-- II-II.3.1, arg. 3. The objection appeals to Galatians on faith working through love and compares other outward deeds that faith also motivates. -/
theorem being_prompted_by_faith_does_not_by_itself_mark_an_act_as_faiths_proper_expression
    {A : Type}
    (promptedByFaith properActOfFaith : A → Prop)
    (work : A)
    (throughLove : promptedByFaith work)
    (properVirtue : ¬ properActOfFaith work) :
    ¬ (∀ a, promptedByFaith a → properActOfFaith a) := fun h => properVirtue (h work throughLove)

/-- II-II.3.1, s. c.. The gloss on Second Thessalonians identifies confession as a work of faith. The identification transfers the predicate to the act described. -/
theorem the_gloss_reads_pauls_work_of_faith_as_profession
    {A : Type}
    (properWork : A → Prop)
    (glossedWork confession : A)
    (paulinePhrase : properWork glossedWork)
    (identification : glossedWork = confession) :
    properWork confession := identification ▸ paulinePhrase

/-- II-II.3.1, ad 1. Aquinas assigns profession of belief, thanksgiving and acknowledgment of sin to distinct ends and virtues. The classification distinguishes all three scriptural uses. -/
inductive ConfessionKind where
  | professingFaith | thanksgiving | acknowledgingSin
  deriving DecidableEq

inductive ConfessionEnd where
  | declaringBelief | honoringGod | remissionOfFault
  deriving DecidableEq

def endOfConfession : ConfessionKind → ConfessionEnd
  | .professingFaith => .declaringBelief
  | .thanksgiving => .honoringGod
  | .acknowledgingSin => .remissionOfFault

theorem the_three_scriptural_uses_of_confession_are_distinguished_by_their_ends :
    (∀ a b, endOfConfession a = endOfConfession b → a = b) ∧
    (∀ e, ∃ a, endOfConfession a = e) := by
  constructor
  · intro a b
    cases a <;> cases b <;> simp [endOfConfession]
  · intro e
    cases e with
    | declaringBelief => exact ⟨.professingFaith, rfl⟩
    | honoringGod => exact ⟨.thanksgiving, rfl⟩
    | remissionOfFault => exact ⟨.acknowledgingSin, rfl⟩

/-- II-II.3.1, ad 2. Aquinas attributes to fortitude the removal of an impediment and to faith the proper determination of the testimony. -/
theorem removing_fear_and_directly_eliciting_confession_are_distinct_causal_roles
    {V A : Type}
    (removesImpediment directlyElicits : V → A → Prop)
    (faith courage : V)
    (act : A)
    (overcomesFear : removesImpediment courage act)
    (profession : directlyElicits faith act)
    (distinctRole : ¬ directlyElicits courage act) :
    directlyElicits faith act ∧ ¬ (∀ v, removesImpediment v act → directlyElicits v act) := ⟨profession, fun h => distinctRole (h courage overcomesFear)⟩

/-- II-II.3.1, ad 3. The reply distinguishes commanding through charity and other virtues from the direct expression of faith in confession. -/
theorem faith_can_command_another_virtues_act_without_eliciting_it_directly
    {A : Type}
    (commandedByFaith elicitedByFaith : A → Prop)
    (goodWork confession : A)
    (mediated : commandedByFaith goodWork ∧ ¬ elicitedByFaith goodWork)
    (directExpression : elicitedByFaith confession) :
    elicitedByFaith confession ∧ ¬ (∀ a, commandedByFaith a → elicitedByFaith a) := ⟨directExpression, fun h => mediated.2 (h goodWork mediated.1)⟩

/-- II-II.3.2, arg. 1. The first objection infers from the possibility of attaining the proximate end of faith in silence. -/
theorem interior_union_with_divine_truth_can_occur_without_exterior_profession
    {P : Type}
    (unitedToTruth confessesOutwardly : P → Prop)
    (believer : P)
    (interiorEnd : unitedToTruth believer)
    (silence : ¬ confessesOutwardly believer) :
    ¬ (∀ p, unitedToTruth p → confessesOutwardly p) := fun h => silence (h believer interiorEnd)

/-- II-II.3.2, arg. 2. The objection treats profession as manifestation to another and gives only appointed teachers a duty to instruct. -/
theorem restricting_public_profession_to_teachers_would_release_every_other_believer
    {P : Type}
    (owesProfession holdsTeachingOffice : P → Prop)
    (learner : P)
    (restrictedPurpose : ∀ p, owesProfession p → holdsTeachingOffice p)
    (noOffice : ¬ holdsTeachingOffice learner) :
    ¬ owesProfession learner := fun h => noOffice (restrictedPurpose learner h)

/-- II-II.3.2, arg. 3. The objection appeals to First Corinthians on giving no offense and supposes that disturbance alone rules out a duty to speak. -/
theorem a_rule_against_every_disturbance_would_exclude_profession_on_some_occasions
    {O : Type}
    (speakingDisturbs owesProfession : O → Prop)
    (occasion : O)
    (reaction : speakingDisturbs occasion)
    (uniformRestriction : ∀ c, speakingDisturbs c → ¬ owesProfession c) :
    ¬ (∀ c, owesProfession c) := fun h => uniformRestriction occasion reaction (h occasion)

/-- II-II.3.2, s. c.. In Romans 10 inward belief and outward confession receive distinguishable relations to justification and salvation. -/
theorem romans_assigns_the_mouth_a_role_in_confession_ordered_to_salvation
    {A E : Type}
    (orderedTo : A → E → Prop)
    (belief confession : A)
    (justice salvation : E)
    (heart : orderedTo belief justice)
    (mouth : orderedTo confession salvation)
    (acts : belief ≠ confession) :
    ∃ a b, a ≠ b ∧ orderedTo a justice ∧ orderedTo b salvation := ⟨belief, confession, acts, heart, mouth⟩

/-- II-II.3.2, ad 1. Aquinas subjects the proximate end of faith to charity: when a neighbor needs the witness, union with truth alone does not discharge the occasion-specific obligation. -/
theorem an_interior_act_can_leave_a_further_obligation_to_a_neighbor_unfulfilled
    {O : Type}
    (inwardUnion neighborNeedsWitness mustConfess : O → Prop)
    (occasion : O)
    (faith : inwardUnion occasion)
    (need : neighborNeedsWitness occasion)
    (charity : ∀ c, neighborNeedsWitness c → mustConfess c) :
    ∃ c, inwardUnion c ∧ mustConfess c := ⟨occasion, faith, charity occasion need⟩

/-- II-II.3.2, ad 2. Aquinas allows necessity to call any believer to profess faith, while ordinary public instruction belongs to an office. -/
theorem an_exceptional_duty_to_confirm_others_can_extend_beyond_the_teaching_office
    {P : Type}
    (appointedTeacher calledInNecessity owesProfession : P → Prop)
    (learner : P)
    (noOffice : ¬ appointedTeacher learner)
    (danger : calledInNecessity learner)
    (obligation : ∀ p, calledInNecessity p → owesProfession p) :
    ¬ (∀ p, owesProfession p → appointedTeacher p) := fun h => noOffice (h learner (obligation learner danger))

/-- II-II.3.2, ad 3. Aquinas contrasts disturbance serving no good with an occasion of necessity or expected benefit, invoking different Gospel episodes. -/
theorem disturbance_cannot_alone_decide_a_case_in_which_profession_is_necessary
    {O : Type}
    (unsettles servesFaith mustSpeak : O → Prop)
    (occasion : O)
    (disturbance : unsettles occasion)
    (benefit : servesFaith occasion)
    (needOnThisOccasion : servesFaith occasion → mustSpeak occasion) :
    ¬ (∀ c, unsettles c → ¬ mustSpeak c) := fun h => h occasion disturbance (needOnThisOccasion benefit)

end Aquinas.ConfessionDisputed
