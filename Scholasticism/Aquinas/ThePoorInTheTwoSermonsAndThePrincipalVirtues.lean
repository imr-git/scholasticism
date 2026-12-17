import Scholasticism.Aquinas.MoralCardinalVirtues
import Scholasticism.Aquinas.MoralIntellectualVirtues
import Scholasticism.Aquinas.TwoNaturalPrinciplesAndTheMeasureOfGrace

namespace Aquinas.ThePoorInTheTwoSermonsAndThePrincipalVirtues

/-- Capacity for an excellent operation does not by itself ensure its good
use. Prudence differs from a craft on precisely this condition. -/
theorem a_craftsman_with_an_unrectified_aim_exhibits_the_limit_of_capacity_as_a_cardinal_condition
    {H : Type} (facility directsUse principal : H → Prop) (art : H)
    (ability : facility art) (choice : ¬ directsUse art) (chief : ∀ h, principal h → directsUse h) :
    (facility art ∧ ¬ principal art) ∧ ¬ (∀ h, facility h → principal h) := by
  have limit := MoralCardinalVirtues.mere_facility_does_not_meet_the_cardinal_condition
    facility directsUse principal art ability choice chief
  exact ⟨limit, fun h => limit.2 (h art ability)⟩

/-- Comparison by subject and comparison by the goodness of practical use
can run in different directions. The witness is an accomplished artisan
whose appetite is out of order; the exception is prudence. -/
theorem excellence_of_an_intellectual_subject_does_not_make_every_intellectual_ability_prudence
    {P : Type} (craft right prudent : P → Prop) (artisan goodJudge : P)
    (art : craft artisan) (defect : ¬ right artisan) (criterion : ∀ x, prudent x → right x)
    (judgment : prudent goodJudge) :
    (craft artisan ∧ ¬ prudent artisan) ∧ (prudent goodJudge ∧ right goodJudge) ∧
    ¬ (∀ x, craft x → right x) := by
  have contrast := MoralIntellectualVirtues.art_and_prudence_require_different_dispositions
    craft right prudent artisan art defect criterion
  exact ⟨contrast,⟨judgment,criterion goodJudge judgment⟩,fun all => defect (all artisan art)⟩

/-- Equal possession of a generic description can accompany unequal
perfection in the things. An analogical ordering can further differ in the
degree to which the common account itself is realized. -/
theorem equality_in_a_univocal_account_and_priority_in_an_analogical_account_are_distinct_comparisons :
    let common := fun (_ : Bool) => ()
    let grade := fun first : Bool => if first then 2 else 1
    (common true = common false ∧ grade false < grade true) ∧
    ¬ (∀ a b, common a = common b → grade a = grade b) := by
  exact ⟨⟨rfl,by decide⟩,fun same => (by decide : (2:Nat) ≠ 1) (same true false rfl)⟩

/-- The priority of a supernatural end leaves a legitimately restricted
comparison of virtues under the ordinary account of human excellence. -/
theorem the_supernatural_end_can_exceed_the_comparison_in_which_a_human_virtue_is_principal
    {P G : Type} (natural principal : P → Prop) (directs : P → G → Prop) (withinNature : G → Prop)
    (beatitude : G) (humanChief : P) (inScope : natural humanChief ∧ principal humanChief)
    (beyond : ¬ withinNature beatitude) (proportion : ∀ p g, natural p → directs p g → withinNature g)
    (gift : ∃ p, directs p beatitude) :
    (natural humanChief ∧ principal humanChief) ∧
    (∃ p, directs p beatitude ∧ ¬ natural p) ∧ ¬ directs humanChief beatitude := by
  have higher := TwoNaturalPrinciplesAndTheMeasureOfGrace.the_gift_for_a_supernatural_end_requires_a_principle_beyond_the_natural_measure
    natural directs withinNature beatitude beyond proportion gift
  exact ⟨inScope,higher.1,fun h => beyond (proportion humanChief beatitude inScope.1 h)⟩

/-- The list of four is Ambrose's exegetical testimony. Reconstruction of
a cardinal virtue from the list uses a further judgment concerning it.
Neither enumeration nor its numerical coincidence supplies a verbal
qualification missing from one Gospel. -/
theorem ambroses_common_interpretation_leaves_distinct_the_wording_of_the_two_gospel_lemmas
    {L I : Type} (reading : L → I) (expressesSpirit : L → Prop) (luke matthew : L)
    (common : reading luke = reading matthew) (first : ¬ expressesSpirit luke) (second : expressesSpirit matthew) :
    (reading luke = reading matthew ∧ luke ≠ matthew) ∧
    ¬ (∀ x y, reading x = reading y → (expressesSpirit x ↔ expressesSpirit y)) :=
  ⟨⟨common,fun eq => first (eq ▸ second)⟩,fun all => first ((all luke matthew common).mpr second)⟩

inductive GospelBlessing where
  | poor | hungry | weeping | hatedForFaith
  deriving DecidableEq

def ambrosianReading : GospelBlessing → MoralCardinalVirtues.Cardinal
  | .poor => .temperance
  | .hungry => .justice
  | .weeping => .prudence
  | .hatedForFaith => .fortitude

/-- Ambrose's four associations. Their exhaustiveness here concerns his
reading of the passage. The further comparison with Aquinas's rational
tasks uses the next article's separate argument. -/
theorem the_four_blessings_named_by_ambrose_correspond_to_the_four_cardinal_virtues_and_their_tasks
    (v : MoralCardinalVirtues.Cardinal) :
    (∃ b, ambrosianReading b = v ∧ ∀ c, ambrosianReading c = v → c = b) ∧
    (∃ t, MoralCardinalVirtues.chiefVirtue t = v ∧ ∀ u, MoralCardinalVirtues.chiefVirtue u = v → u = t) := by
  constructor
  · cases v with
    | prudence => exact ⟨.weeping,rfl,fun b hb => by cases b <;> cases hb <;> rfl⟩
    | justice => exact ⟨.hungry,rfl,fun b hb => by cases b <;> cases hb <;> rfl⟩
    | temperance => exact ⟨.poor,rfl,fun b hb => by cases b <;> cases hb <;> rfl⟩
    | fortitude => exact ⟨.hatedForFaith,rfl,fun b hb => by cases b <;> cases hb <;> rfl⟩
  · exact MoralCardinalVirtues.four_tasks_distinguish_four_virtues v

/-- Ambrose makes the cause of persecution essential to the example.
Resentment for wrongdoing and suffering for fidelity can both attract
hostility while supplying different evidence about fortitude. -/
theorem hostility_without_its_cause_cannot_identify_ambroses_instance_of_fortitude
    {P : Type} (hated forFaith witness : P → Prop) (faithful offender : P)
    (faith : hated faithful ∧ forFaith faithful) (other : hated offender ∧ ¬ forFaith offender)
    (interpretation : ∀ p, witness p ↔ hated p ∧ forFaith p) :
    witness faithful ∧ (hated offender ∧ ¬ witness offender) ∧ ¬ (∀ p, hated p → witness p) := by
  have outside : ¬ witness offender := fun h => other.2 ((interpretation offender).mp h).2
  exact ⟨(interpretation faithful).mpr faith,⟨other.1,outside⟩,fun all => outside (all offender other.1)⟩

end Aquinas.ThePoorInTheTwoSermonsAndThePrincipalVirtues
