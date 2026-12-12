import Scholasticism.Aquinas.MoralAngerCauses
import Scholasticism.Aquinas.TheMeasureOfRedressAndThePersistenceOfHatred

namespace Aquinas.TheSoftAnswerAndTheInjuryDoneByAFriend

/-- A surrender can acknowledge an earlier injury while reversing its appearance of
disrespect. The biblical reading concerns that sign of regard, not an inference from a quiet voice alone. -/
theorem a_soft_answer_can_mitigate_anger_while_the_offense_remains_an_acknowledged_fact
    {P : Type} (admits respect lessContempt calms spokeSoftly offended : P → Prop)
    (penitent quiet : P) (confession : admits penitent) (past : offended penitent)
    (humble : spokeSoftly penitent) (honors : ∀ x, admits x → respect x)
    (sign : ∀ x, respect x → lessContempt x) (remedy : ∀ x, lessContempt x → calms x)
    (toneAlone : spokeSoftly quiet ∧ ¬ respect quiet) :
    (offended penitent ∧ spokeSoftly penitent ∧ calms penitent) ∧ ¬ (∀ x, spokeSoftly x → respect x) := by
  have mild := MoralAngerCauses.acknowledgment_can_mitigate_anger admits respect lessContempt calms
    penitent confession honors sign remedy
  exact ⟨⟨past, humble, mild⟩, fun h => toneAlone.2 (h quiet toneAlone.1)⟩

/-- The attitude imputed by the angry person can run in opposite directions for two
persons of the same lower standing. Lower standing does not on its own yield an injustice. -/
theorem the_same_lower_standing_can_accompany_an_affront_or_a_request_for_pardon
    {P : Type} (lower slight supplicates seemsUnfitting seemsRespectful disposedToAnger : P → Prop)
    (offender suppliant : P) (cases : (lower offender ∧ slight offender) ∧ (lower suppliant ∧ supplicates suppliant))
    (appraisal : ∀ x, lower x → slight x → seemsUnfitting x)
    (raises : ∀ x, seemsUnfitting x → disposedToAnger x) (esteem : ∀ x, supplicates x → seemsRespectful x)
    (calm : ∀ x, seemsRespectful x → ¬ disposedToAnger x) :
    seemsUnfitting offender ∧ seemsRespectful suppliant ∧
    (disposedToAnger offender ∧ ¬ disposedToAnger suppliant) ∧ ¬ (∀ x, lower x → disposedToAnger x) := by
  have slighted := appraisal offender cases.1.1 cases.1.2
  have regard := esteem suppliant cases.2.2
  have quiet := calm suppliant regard
  exact ⟨slighted, regard, ⟨raises offender slighted, quiet⟩, fun h => quiet (h suppliant cases.2.1)⟩

/-- The dog and the seated person illustrate appeasement. An outward posture that
averts an animal's bite is not sufficient to identify a human confession of wrongdoing. -/
theorem sparing_the_seated_person_can_illustrate_appeasement_without_attributing_penitence_to_the_dog
    {E : Type} (seated spared confession : E → Prop) (encounter : E)
    (posture : seated encounter) (response : ∀ e, seated e → spared e)
    (wordless : ¬ confession encounter) :
    spared encounter ∧ ¬ (∀ e, spared e → confession e) :=
  ⟨response encounter posture, fun h => wordless (h encounter (response encounter posture))⟩

/-- There are two independent reasons in the second reply. The first is the
impossibility of making this person feel the injury. The second also applies to
a living person whose suffering already exceeds the measure deemed due. -/
theorem death_and_an_excess_of_prior_suffering_can_each_remove_a_ground_for_further_redress
    {P : Type} (dead canFeel canMakeFeel : P → Prop) (suffered : P → Nat) (due : Nat)
    (deceased survivor : P) (death : dead deceased) (insensible : ∀ p, dead p → ¬ canFeel p)
    (condition : ∀ p, canMakeFeel p → canFeel p) (living : canFeel survivor)
    (excess : due < suffered survivor) :
    ¬ canMakeFeel deceased ∧ ¬ dead survivor ∧ ¬ suffered survivor ≤ due ∧
    ¬ (∀ p, ¬ suffered p ≤ due → dead p) := by
  have limit := TheMeasureOfRedressAndThePersistenceOfHatred.judged_recompense_has_a_limit_that_unqualified_pursuit_of_harm_need_not_have due
  have beyond := limit.2.2.1 (suffered survivor) excess
  have alive := fun h => insensible survivor h living
  exact ⟨fun h => insensible deceased death (condition deceased h), alive, beyond, fun h => alive (h survivor beyond)⟩

/-- A friend is expected to help. A positive injury and the withholding of owed
help can each violate that expectation without requiring any social inferiority. -/
theorem a_friends_harm_or_failure_to_help_can_appear_unfitting_without_any_lower_rank
    {E : Type} (friend hurts withholds helpExpected treatsAsSlight lower : E → Prop)
    (active omitted : E) (a : friend active ∧ hurts active)
    (b : friend omitted ∧ withholds omitted ∧ ¬ hurts omitted ∧ ¬ lower omitted)
    (bond : ∀ e, friend e → helpExpected e)
    (treachery : ∀ e, friend e → hurts e → treatsAsSlight e)
    (failure : ∀ e, helpExpected e → withholds e → treatsAsSlight e) :
    treatsAsSlight active ∧ treatsAsSlight omitted ∧
    ¬ (∀ e, treatsAsSlight e → hurts e) ∧ ¬ (∀ e, treatsAsSlight e → lower e) := by
  have breach := failure omitted (bond omitted b.1) b.2.1
  exact ⟨treachery active a.1 a.2, breach, fun h => b.2.2.1 (h omitted breach),
    fun h => b.2.2.2 (h omitted breach)⟩

/-- In Lombard's exposition of the Psalm the curse from a declared enemy can be foreseen.
A former companion's attack can add the pain of violated trust even if both utter the same words. -/
theorem the_same_reproach_can_be_easier_to_bear_from_an_open_enemy_than_from_a_former_companion
    {E W : Type} (words : E → W) (expected betrayed : E → Prop) (burden : E → Nat)
    (enemy companion : E) (same : words enemy = words companion)
    (publicHostility : expected enemy ∧ ¬ betrayed enemy)
    (breach : ¬ expected companion ∧ betrayed companion)
    (weight : ∀ a b, words a = words b → expected a → ¬ betrayed a →
      ¬ expected b → betrayed b → burden a < burden b) :
    burden enemy < burden companion ∧ ¬ (∀ a b, words a = words b → burden a = burden b) := by
  have heavier := weight enemy companion same publicHostility.1 publicHostility.2 breach.1 breach.2
  exact ⟨heavier, fun h => Nat.ne_of_lt heavier (h enemy companion same)⟩

/-- When death is regarded as the last of the evils that could be inflicted, the second
reason in the reply can be represented by an upper bound on every proposed recompense. -/
theorem once_the_greatest_penalty_has_been_suffered_no_strict_increase_can_still_be_due
    (already due : Nat) (last : due ≤ already) :
    ¬ (∃ next, already < next ∧ next ≤ due) ∧ (due < already → ¬ already ≤ due) := by
  constructor
  · rintro ⟨next, more, allowed⟩
    exact Nat.not_lt_of_ge (Nat.le_trans allowed last) more
  · exact fun excess => Nat.not_le_of_gt excess

end Aquinas.TheSoftAnswerAndTheInjuryDoneByAFriend
