import Scholasticism.Aquinas.MoralAngerCauses
import Scholasticism.Aquinas.TheAngerOfMatthewAndTheOrderOfVoluntaryPassionDisputed

import Scholasticism.Aquinas.TheMeasureOfRedressAndThePersistenceOfHatred

namespace Aquinas.WhoseInjuryMovesSomeoneToAnger

/-- In the response, the previous wrong is the matter of the proposed redress.
The attribution of that wrong to the subject's own concerns explains why it moves this subject. -/
theorem the_wrong_one_seeks_to_redress_must_be_taken_as_ones_own_concern
    {P E : Type} (anger redress resistsAsOwn : P → E → Prop) (wrong : E → Prop)
    (p : P) (e : E) (aim : ∀ x i, anger x i → redress x i)
    (prior : ∀ x i, redress x i → wrong i)
    (motive : ∀ x i, redress x i → resistsAsOwn x i) :
    (anger p e → wrong e ∧ resistsAsOwn p e) ∧
    (¬ resistsAsOwn p e → ¬ anger p e) :=
  ⟨fun h => ⟨prior p e (aim p e h), motive p e (aim p e h)⟩,
    MoralAngerCauses.anger_takes_the_injury_personally anger redress resistsAsOwn p e aim motive⟩

/-- Rhetoric II.4 supplies a different motive for enmity. A judgment of someone's character
can supply it even where the observer finds no prior injury touching himself. -/
theorem hostility_at_someones_character_can_arise_without_a_personal_motive_for_redress
    {P E : Type} (observer : P) (e : E) (anger redress concerns : P → E → Prop)
    (judgesCharacter hostile : P → Prop) (wrong : E → Prop)
    (aim : ∀ x i, anger x i → redress x i) (prior : ∀ x i, redress x i → wrong i)
    (motive : ∀ x i, redress x i → concerns x i)
    (judgment : judgesCharacter observer) (enmity : ∀ x, judgesCharacter x → hostile x)
    (unrelated : ¬ concerns observer e) :
    hostile observer ∧ ¬ anger observer e :=
  ⟨enmity observer judgment, (the_wrong_one_seeks_to_redress_must_be_taken_as_ones_own_concern
    anger redress concerns wrong observer e aim prior motive).2 unrelated⟩

/-- The reply reads the Psalm as an attribution of just judgment. The likeness concerns
a just end, as in II-II.158.1. Neither a passion in God nor effective harm to him is needed. -/
theorem the_judgment_named_by_the_psalm_is_compatible_with_the_immunity_asserted_in_job
    {P G M : Type} (goal : P → G) (mode : P → M) (sensitive : M → Prop)
    (god human : P) (judges harmed : P → Prop) (likeness : goal human = goal god)
    (passion : sensitive (mode human)) (simplicity : ¬ sensitive (mode god))
    (psalm : judges god) (job : ¬ harmed god) :
    judges god ∧ ¬ harmed god ∧ goal human = goal god ∧ mode human ≠ mode god := by
  have modes := TheAngerOfMatthewAndTheOrderOfVoluntaryPassionDisputed.the_divine_and_human_desire_for_good_can_share_an_end_while_only_the_human_mode_involves_sensitive_appetite
    goal mode sensitive god human likeness passion simplicity
  exact ⟨psalm, job, modes⟩

/-- Commandments and providential care account for two ways an act can be against God
on the sinner's side. The harmed person in the second route may be the sinner himself. -/
theorem contemning_a_command_and_harming_a_protected_person_each_give_a_wrong_against_god
    {A P : Type} (contemns againstGod damagesGod : A → Prop)
    (harms : A → P → Prop) (inCare : P → Prop)
    (command : ∀ a, contemns a → againstGod a)
    (care : ∀ a p, harms a p → inCare p → againstGod a)
    (immune : ∀ a, ¬ damagesGod a) (a b : A) (p : P)
    (disregard : contemns a) (injury : harms b p) (kept : inCare p) :
    (againstGod a ∧ ¬ damagesGod a) ∧ (againstGod b ∧ ¬ damagesGod b) ∧
      ¬ (∀ act, againstGod act → damagesGod act) :=
  ⟨⟨command a disregard, immune a⟩, ⟨care b p injury kept, immune b⟩,
    fun h => immune b (h b (care b p injury kept))⟩

/-- Affinity, friendship and common nature are alternative connections. A stranger supplies
a witness where the injury is personally relevant without making the observer its direct victim. -/
theorem common_nature_can_make_an_injury_to_a_stranger_concern_a_bystander
    {P E : Type} (kin friend sharesNature : P → P → Prop) (hit concerns : P → E → Prop)
    (connection : ∀ x y i, (kin x y ∨ friend x y ∨ sharesNature x y) → hit y i → concerns x i)
    (observer stranger : P) (e : E) (strangers : ¬ kin observer stranger ∧ ¬ friend observer stranger)
    (common : sharesNature observer stranger) (victim : hit stranger e) (untouched : ¬ hit observer e) :
    (∀ x y i, (kin x y ∨ friend x y) → hit y i → concerns x i) ∧
    ((¬ kin observer stranger ∧ ¬ friend observer stranger) ∧ concerns observer e) ∧
    ¬ (∀ x i, concerns x i → hit x i) := by
  have concern := connection observer stranger e (Or.inr (Or.inr common)) victim
  refine ⟨?_, ⟨strangers, concern⟩, fun h => untouched (h observer e concern)⟩
  intro x y i related harmed
  exact connection x y i (related.elim Or.inl (fun f => Or.inr (Or.inl f))) harmed

/-- The student in Rhetoric II.2 counts an undertaking as a good of his own.
His judgment that contempt touches him can be reconstructed even in the objection's unharmed case. -/
theorem contempt_for_philosophy_can_be_taken_personally_by_a_student_who_suffers_no_direct_harm
    {P S : Type} (studies owns feelsSlighted : P → S → Prop) (despised : S → Prop)
    (damaged : P → Prop) (student : P) (philosophy : S)
    (identifies : ∀ p s, studies p s → owns p s)
    (interprets : ∀ p s, owns p s → despised s → feelsSlighted p s)
    (pursuit : studies student philosophy) (slight : despised philosophy) (unhurt : ¬ damaged student) :
    owns student philosophy ∧ feelsSlighted student philosophy ∧
    ¬ (∀ p s, feelsSlighted p s → damaged p) := by
  have valued := identifies student philosophy pursuit
  have reflected := interprets student philosophy valued slight
  exact ⟨valued, reflected, fun h => unhurt (h student philosophy reflected)⟩

/-- Two silent responses separate the outward sign from the meaning put upon it.
The positive act the insulter attributes is slighting him. This formalizes his inference,
and allows that the speaker who remains silent need never actually have despised him. -/
theorem the_insulter_can_read_an_act_of_contempt_into_silence_without_establishing_the_intention
    {E : Type} (silent readsContempt imputesAct intended : E → Prop)
    (slightIsAnAct : ∀ e, readsContempt e → imputesAct e)
    (misread quiet : E) (first : silent misread ∧ readsContempt misread ∧ ¬ intended misread)
    (other : silent quiet ∧ ¬ readsContempt quiet) :
    imputesAct misread ∧ misread ≠ quiet ∧
    ¬ (∀ e, silent e → readsContempt e) ∧ ¬ (∀ e, imputesAct e → intended e) := by
  have attributed := slightIsAnAct misread first.2.1
  exact ⟨attributed, fun equal => other.2 (equal ▸ first.2.1),
    fun h => other.2 (h quiet other.1), fun h => first.2.2 (h misread attributed)⟩

/-- The printed cross-reference to I–II.46.6 identifies the description under which
anger seeks another's hurt. Even the same outward loss, with an actual prior wrong,
need not give the hostile and the angry person the same end. -/
theorem the_same_loss_can_be_sought_in_redress_of_a_prior_wrong_and_under_a_different_description_in_hatred
    {A E : Type} (anger hatred : A) (loss injury : E) (aims redresses : A → E → Prop)
    (asHarm asJust unconditional measured eligible : A → Prop) (wrong : E → Prop)
    (same : aims anger loss ∧ aims hatred loss) (ill : asHarm hatred) (redress : asJust anger)
    (bare : ∀ a, asHarm a → unconditional a) (qualified : ∀ a, asJust a → ¬ unconditional a)
    (justice : ∀ a, asJust a → measured a → eligible a)
    (limit : ∀ a, eligible a → ¬ unconditional a)
    (prior : ∀ a i, redresses a i → wrong i) (occasion : redresses anger injury) :
    wrong injury ∧ anger ≠ hatred ∧ (measured anger → eligible anger) ∧ ¬ eligible hatred := by
  have formal := TheMeasureOfRedressAndThePersistenceOfHatred.unqualified_ill_will_and_apparently_just_redress_can_differ_in_eligibility_for_justice
    anger hatred loss aims asHarm asJust unconditional measured eligible same ill redress bare qualified justice limit
  exact ⟨prior anger injury occasion, formal.1, formal.2.1, formal.2.2.1⟩

end Aquinas.WhoseInjuryMovesSomeoneToAnger
