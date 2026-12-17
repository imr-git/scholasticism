import Scholasticism.Aquinas.SharedPastureAndTheTitlesOfEcclesiasticalGoodsDisputed
import Scholasticism.Aquinas.VowsAndPromise
import Scholasticism.Lombard.SeparatedSpousesStatusAndVowsArguments

namespace Aquinas.DeliberationPromiseAndTheScopeOfAVowDisputed

/-- II-II.88.1, arg. 1. The objector cites a proposed definition by a settled good purpose. That definition makes purpose sufficient only if its added words about binding oneself can all be supplied without a promise. -/
theorem the_objection_from_a_deliberated_purpose_turns_on_whether_the_definition_already_contains_a_promise
    {A : Type}
    (settledPurpose includesUndertaking vow : A → Prop)
    (intention : A)
    (purpose : settledPurpose intention)
    (proposedReading : ∀ a, settledPurpose a → includesUndertaking a)
    (citedDefinition : ∀ a, settledPurpose a → includesUndertaking a → vow a) :
    vow intention := citedDefinition intention purpose (proposedReading intention purpose)

/-- II-II.88.1, arg. 2. The objection derives vow from willing and distinguishes purpose from rational promise. The conclusion that only will acts requires the name’s source to determine every constitutive act. -/
theorem an_etymology_from_the_will_specifies_the_sole_eliciting_power_only_under_an_additional_rule
    {A : Type}
    (namedFromWill solelyInWill : A → Prop)
    (vow : A)
    (etymology : namedFromWill vow)
    (exclusivity : ∀ a, namedFromWill a → solelyInWill a) :
    solelyInWill vow := exclusivity vow etymology

/-- II-II.88.1, arg. 3. The objection reads Luke 9 as binding a person on purpose alone. It reaches that conclusion by identifying the purpose with the commencement described in the image. -/
theorem the_plough_objection_identifies_resolving_to_work_with_already_putting_a_hand_to_the_plough
    {A : Type}
    (resolves alreadyBegun liableOnTurningBack : A → Prop)
    (work : A)
    (purpose : resolves work)
    (identification : ∀ a, resolves a → alreadyBegun a)
    (luke : ∀ a, alreadyBegun a → liableOnTurningBack a) :
    liableOnTurningBack work := luke work (identification work purpose)

/-- II-II.88.1, s. c.. The contrary takes Ecclesiastes 5 on the faithless promise as specifying what is broken when a vow is unfulfilled. The relation grounds classification of the vow under promise. -/
theorem ecclesiastes_names_failure_to_perform_a_vow_as_unfaithfulness_to_a_promise
    {A : Type}
    (brokenVow unfulfilledPromise : A → Prop)
    (undertaking : A)
    (failure : brokenVow undertaking)
    (ecclesiastes : ∀ a, brokenVow a → unfulfilledPromise a) :
    ∃ a, brokenVow a ∧ unfulfilledPromise a := ⟨undertaking, failure, ecclesiastes undertaking failure⟩

/-- II-II.88.1, ad 1. Aquinas replies that a promise following deliberation confirms the good purpose. The earlier analysis distinguishes three necessary conditions combined in the completed vow. -/
theorem deliberation_grounding_a_settled_vow_does_not_eliminate_the_promise_by_which_it_is_confirmed
    {A : Type}
    (vow promise purpose deliberated : A → Prop)
    (completion : ∀ a, vow a → promise a)
    (commitment : ∀ a, promise a → purpose a)
    (counsel : ∀ a, purpose a → deliberated a) :
    ∀ a, vow a → promise a ∧ purpose a ∧ deliberated a := Aquinas.VowsAndPromise.a_vow_implies_purpose_and_prior_deliberation vow promise purpose deliberated completion commitment counsel

/-- II-II.88.1, ad 2. The reply distinguishes the origin of motion in will from the act of promising in reason. These roles can be filled by different powers in the same vow. -/
theorem the_will_can_move_reason_to_make_the_promise_without_being_the_immediate_power_that_orders_it
    {P A : Type}
    (movesTo elicits : P → A → Prop)
    (will reason : P)
    (promise : A)
    (movement : movesTo will promise)
    (ordering : elicits reason promise)
    (distinction : will ≠ reason) :
    ∃ p q, movesTo p promise ∧ elicits q promise ∧ p ≠ q := ⟨will, reason, movement, ordering, distinction⟩

/-- II-II.88.1, ad 3. Aquinas compares promising with putting one’s hand to the plough before actually ploughing. The promise marks a beginning intermediate between mere purpose and completed performance. -/
theorem a_promise_can_begin_an_undertaking_before_the_deed_itself_is_done
    {A : Type}
    (hasPromised undertakingBegun finished : A → Prop)
    (commitment : A)
    (promise : hasPromised commitment)
    (commencement : ∀ a, hasPromised a → undertakingBegun a)
    (notYet : ¬ finished commitment) :
    undertakingBegun commitment ∧ ¬ finished commitment := ⟨commencement commitment promise, notYet⟩

/-- II-II.88.2, arg. 1. The objector cites the baptismal renunciation and Jacob’s profession. If the baptismal obligation concerns a necessary good, its voluntary promise is a counterexample to the proposed total exclusion. -/
theorem the_baptismal_promise_falls_outside_an_exhaustive_restriction_to_supererogatory_matter
    {A : Type}
    (vowed necessaryForSalvation supererogatory : A → Prop)
    (baptismalPromise : A)
    (baptism : vowed baptismalPromise)
    (necessity : necessaryForSalvation baptismalPromise)
    (distinction : ∀ a, necessaryForSalvation a → ¬ supererogatory a) :
    ¬ (∀ a, vowed a → supererogatory a) := fun h => distinction baptismalPromise necessity (h baptismalPromise baptism)

/-- II-II.88.2, arg. 2. The objection juxtaposes Hebrews 11 and Judges 11. The inference from praise for faith to approval of a particular wrongful act needs a separate premise. -/
theorem mention_of_jephthah_among_the_faithful_does_not_by_itself_authorize_every_deed_in_his_narrative
    {P A : Type}
    (praisedForFaith : P → Prop)
    (performs : P → A → Prop)
    (permissible : A → Prop)
    (jephthah : P)
    (wrongfulDeed : A)
    (hebrews : praisedForFaith jephthah)
    (judges : performs jephthah wrongfulDeed)
    (wrong : ¬ permissible wrongfulDeed) :
    ¬ (∀ p a, praisedForFaith p → performs p a → permissible a) := fun h => wrong (h jephthah wrongfulDeed hebrews judges)

/-- II-II.88.2, arg. 3. The objection observes that people undertake harmful or pointless commitments. The fact that words of promise were spoken cannot guarantee a fitting object. -/
theorem the_existence_of_an_imprudent_undertaking_distinguishes_what_is_in_fact_vowed_from_what_is_fitting_to_vow
    {A : Type}
    (promised fittingMatter : A → Prop)
    (imprudentAct : A)
    (undertaking : promised imprudentAct)
    (harmful : ¬ fittingMatter imprudentAct) :
    ¬ (∀ a, promised a → fittingMatter a) := fun h => harmful (h imprudentAct undertaking)

/-- II-II.88.2, s. c.. The contrary cites Deuteronomy 23. Permission to refrain from promising distinguishes an optional vow from an absolutely unavoidable event. -/
theorem deuteronomy_permits_omission_of_the_vow_before_it_is_made
    {A : Type}
    (mayRefrain absolutelyRequired : A → Prop)
    (undertaking : A)
    (deuteronomy : mayRefrain undertaking)
    (necessity : ∀ a, absolutelyRequired a → ¬ mayRefrain a) :
    ¬ absolutelyRequired undertaking := fun h => necessity undertaking h deuteronomy

/-- II-II.88.2, ad 1. The common baptismal vow is freely made about a good required for the end. -/
theorem aquinas_can_include_the_common_baptismal_vow_even_where_its_good_is_necessary_for_salvation
    {A : Type} (baptism : A) (common particular vow renounces voluntary neededForSalvation : A → Prop)
    (baptismal : common baptism) (renunciation : renounces baptism)
    (inclusion : ∀ a, common a → vow a) (distinction : ∀ a, common a → ¬ particular a)
    (freedom : voluntary baptism) (salvific : neededForSalvation baptism) :
    (vow baptism ∧ renounces baptism ∧ voluntary baptism ∧ neededForSalvation baptism) ∧
    ¬ (∀ a, vow a → ¬ neededForSalvation a) := by
  obtain ⟨⟨instanceOfVow, profession⟩, _⟩ :=
    Lombard.the_common_baptismal_renunciation_is_an_instance_of_a_vow
      baptism common particular vow renounces baptismal renunciation inclusion distinction
  exact ⟨⟨instanceOfVow, profession, freedom, salvific⟩, fun all => all baptism instanceOfVow salvific⟩

/-- II-II.88.2, ad 2. Aquinas cites Jerome’s judgment about Jephthah and distinguishes the motive for the vow from the wrongful act that followed. A vow never supplies an obligation to perform an intrinsically wrong act. -/
theorem an_undertaking_with_an_open_outcome_does_not_bind_a_person_to_perform_an_intrinsically_wrong_act
    {A : Type}
    (intrinsicallyWrong permitted obligatoryInFidelity : A → Prop)
    (outcome : A)
    (judges : intrinsicallyWrong outcome)
    (wrong : ∀ a, intrinsicallyWrong a → ¬ permitted a)
    (validObligation : ∀ a, obligatoryInFidelity a → permitted a) :
    ¬ obligatoryInFidelity outcome := fun h => wrong outcome judges (validObligation outcome h)

/-- II-II.88.2, ad 3. Aquinas reads Romans 12 as requiring discretion and excludes a practice that would impose serious and evident harm. An act that fails the proportion required by virtue lacks the relevant ground for obligation. -/
theorem a_vow_of_ascetic_practice_is_limited_by_the_requirement_of_reasonable_service
    {A : Type}
    (measuredByReason virtuous fittingMatter : A → Prop)
    (burdensomePractice : A)
    (immoderate : ¬ measuredByReason burdensomePractice)
    (measure : ∀ a, virtuous a → measuredByReason a)
    (matter : ∀ a, fittingMatter a → virtuous a) :
    ¬ fittingMatter burdensomePractice := fun h => immoderate (measure burdensomePractice (matter burdensomePractice h))

/-- II-II.88.3, arg. 1. The objector cites the treatment of simple promises in human law. Moving from this to absence of any duty of fidelity requires all such duties to be enforceable by civil action. -/
theorem the_objection_from_human_promises_equates_lack_of_a_civil_action_with_absence_of_any_obligation
    {A : Type}
    (civilAction dutyOfFidelity : A → Prop)
    (simplePromise : A)
    (legalLimit : ¬ civilAction simplePromise)
    (identification : ∀ a, dutyOfFidelity a → civilAction a) :
    ¬ dutyOfFidelity simplePromise := fun h => legalLimit (identification simplePromise h)

/-- II-II.88.3, arg. 2. The objection adduces entry that depends on another’s decision. If a house must accept the applicant for entry there to occur, its refusal excludes that performance. -/
theorem a_monasterys_refusal_can_make_entry_at_that_particular_house_impossible
    {H : Type}
    (acceptsApplicant applicantCanEnter : H → Prop)
    (house : H)
    (refusal : ¬ acceptsApplicant house)
    (condition : ∀ h, applicantCanEnter h → acceptsApplicant h) :
    ¬ applicantCanEnter house := fun h => refusal (condition house h)

/-- II-II.88.3, arg. 3. The objector adduces a vow subject to a future condition. If obligation entailed immediate performance in every case, a promise not yet due could have no force at all. -/
theorem the_objection_about_delay_assumes_all_binding_promises_are_due_for_immediate_performance
    {A : Type}
    (dueNow bindingPromise : A → Prop)
    (conditionalVow : A)
    (futureCondition : ¬ dueNow conditionalVow)
    (immediacy : ∀ a, bindingPromise a → dueNow a) :
    ¬ bindingPromise conditionalVow := fun h => futureCondition (immediacy conditionalVow h)

/-- II-II.88.3, s. c.. The contrary reads Ecclesiastes 5 as imposing fulfillment once a vow has been undertaken. Its scope is the person or act already under the promise. -/
theorem ecclesiastes_distinguishes_not_vowing_from_vowing_and_failing_to_render_what_was_promised
    {A : Type}
    (validVow dueFulfillment : A → Prop)
    (undertaking : A)
    (promise : validVow undertaking)
    (ecclesiastes : ∀ a, validVow a → dueFulfillment a) :
    dueFulfillment undertaking := ecclesiastes undertaking promise

/-- II-II.88.3, ad 1. Aquinas distinguishes the honesty required under natural law from the further requirements of a civil obligation. A simple promise can accordingly lack an enforceable title without cancelling fidelity. -/
theorem a_natural_duty_of_fidelity_can_survive_the_absence_of_further_conditions_for_civil_enforcement
    {A : Type}
    (madePromise naturalFidelity civilAction : A → Prop)
    (simplePromise : A)
    (promise : madePromise simplePromise)
    (moralGround : ∀ a, madePromise a → naturalFidelity a)
    (legalLimit : ¬ civilAction simplePromise) :
    naturalFidelity simplePromise ∧ ¬ civilAction simplePromise := ⟨moralGround simplePromise promise, legalLimit⟩

inductive ScopeOfEntryVow where
  | enterReligiousLife | enterThisHouse

inductive ReligiousHouse where
  | originallyPreferred | alternativeHouse
  deriving DecidableEq

def meetsPrincipalObject : ScopeOfEntryVow → ReligiousHouse → Prop
  | .enterReligiousLife, _ => True
  | .enterThisHouse, house => house = .originallyPreferred

/-- II-II.88.3, ad 2. The original scope determines whether an available alternative suffices. -/
theorem a_second_house_can_fulfill_a_general_vow_of_entry_but_not_a_vow_specifically_to_enter_the_first :
    meetsPrincipalObject .enterReligiousLife .alternativeHouse ∧
      ¬ meetsPrincipalObject .enterThisHouse .alternativeHouse := by
  exact ⟨True.intro, by simp [meetsPrincipalObject]⟩

/-- II-II.88.3, ad 3. The reply takes the promiser’s intention as fixing the time or condition. A future deadline precludes a present demand but can accompany a real commitment. -/
theorem a_vow_with_a_future_due_time_can_bind_before_immediate_performance_is_owed
    {T : Type}
    (binds dueNow conditionSatisfied : T → Prop)
    (earlier : T)
    (undertaking : binds earlier)
    (pending : ¬ conditionSatisfied earlier)
    (due : ∀ t, dueNow t → conditionSatisfied t) :
    binds earlier ∧ ¬ dueNow earlier := ⟨undertaking, fun h => pending (due earlier h)⟩

/-- II-II.88.1, co. Aquinas explicitly interprets Lombard IV.38.1 as allowing a wholly inward testimony. -/
theorem lombards_attestation_of_a_voluntary_divine_promise_can_be_wholly_inward
    {U P : Type} (v : U) (inward outward : U → P → Prop)
    (voluntary toGod concerningGod : P → Prop)
    (proper : Lombard.IsProperVow (fun u p => inward u p ∨ outward u p) voluntary toGod concerningGod v)
    (unspoken : ∀ p, ¬ outward v p) :
    ∃ p, inward v p ∧ voluntary p ∧ toGod p ∧ concerningGod p := by
  have attestation :=
    Lombard.a_proper_vow_attests_a_voluntary_promise_to_god_concerning_the_things_of_god
      v (fun u p => inward u p ∨ outward u p) voluntary toGod concerningGod proper
  obtain ⟨p, testimony, freedom, recipient, matter⟩ := attestation.1
  exact ⟨p, testimony.resolve_right (unspoken p), freedom, recipient, matter⟩

end Aquinas.DeliberationPromiseAndTheScopeOfAVowDisputed
