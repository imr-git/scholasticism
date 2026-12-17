import Scholasticism.Aquinas.MoralIntellectualVirtues
import Scholasticism.Aquinas.MoralVirtueDivision

namespace Aquinas.MakingTheWorkAndChoosingHowToAct

inductive Exercise where | build | cut | see | will deriving DecidableEq
inductive Term where | externalMatter | inAgent deriving DecidableEq
def term : Exercise → Term | .build | .cut => .externalMatter | .see | .will => .inAgent

/-- Different products can share the outward mode of making, whereas
seeing and willing illustrate operations completed in the person acting. -/
theorem variation_within_things_made_differs_from_the_difference_between_making_and_acting :
    Exercise.build ≠ .cut ∧ term .build = term .cut ∧
    (Exercise.see ≠ .will ∧ term .see = term .will) ∧ term .will ≠ term .build ∧
    ¬ (∀ a b : Exercise, a ≠ b → term a ≠ term b) := by
  exact ⟨by decide,rfl,⟨by decide,rfl⟩,by decide,
    fun h => h .build .cut (by decide) rfl⟩

/-- The product can be technically successful although the producer lacks
right desire. For prudence, sound judgment about doing depends on the right
orientation toward ends. The distinction of virtues follows this difference. -/
theorem a_skilled_maker_and_a_prudent_chooser_cannot_be_identified_from_technical_success_alone
    {P : Type} (craft right prudent : P → Prop) (builder chooser : P)
    (skill : craft builder) (wrong : ¬ right builder) (practicallyWise : prudent chooser)
    (ends : ∀ p, prudent p → right p) :
    (craft builder ∧ ¬ prudent builder) ∧ right chooser ∧ builder ≠ chooser ∧
    ¬ (∀ p, craft p → prudent p) := by
  have contrast := MoralIntellectualVirtues.art_and_prudence_require_different_dispositions
    craft right prudent builder skill wrong ends
  have good := ends chooser practicallyWise
  exact ⟨contrast,good,fun eq => wrong (eq ▸ good),fun all => contrast.2 (all builder skill)⟩

/-- The parallel between starting points in demonstration and right ends
in acting requires a specifically appetitive condition in prudence. -/
theorem right_practical_judgment_requires_a_good_end_and_the_moral_disposition_that_fits_it
    {P : Type} (prudent judges wellDisposed morallyFormed : P → Prop) (agent : P)
    (practical : prudent agent) (concrete : ∀ p, prudent p → judges p)
    (endRule : ∀ p, judges p → wellDisposed p) (formation : ∀ p, wellDisposed p → morallyFormed p) :
    (judges agent ∧ wellDisposed agent) ∧ morallyFormed agent := by
  have moral := MoralVirtueDivision.practical_reason_requires_well_disposed_ends
    prudent judges wellDisposed morallyFormed agent practical concrete endRule formation
  exact ⟨⟨concrete agent practical,endRule agent (concrete agent practical)⟩,moral⟩

inductive Habit where | art | prudence | speculation deriving DecidableEq
inductive Matter where | contingent | necessary deriving DecidableEq
inductive Perfection where | capacity | goodUse deriving DecidableEq

def matter : Habit → Matter | .art | .prudence => .contingent | .speculation => .necessary
def perfection : Habit → Perfection | .prudence => .goodUse | .art | .speculation => .capacity

/-- For the second objection, comparing by what the habits address and
comparing by how they qualify as virtues gives different pairings. -/
theorem the_shared_contingent_field_and_the_shared_capacity_for_good_work_pair_different_habits :
    (matter .art = matter .prudence ∧ matter .art ≠ matter .speculation) ∧
    (perfection .art = perfection .speculation ∧ perfection .art ≠ perfection .prudence) ∧
    ¬ (∀ h k, matter h = matter k → perfection h = perfection k) := by
  exact ⟨⟨rfl,by decide⟩,⟨rfl,by decide⟩,fun all =>
    (by decide : perfection .art ≠ perfection .prudence) (all .art .prudence rfl)⟩

/-- Intentionally introducing a technical flaw can evidence a capacity
lacking in one who cannot avoid it. Willing a wrong act supplies the
opposite evidence concerning the rectitude required in practical wisdom. -/
theorem control_over_a_technical_error_and_rectitude_in_choice_can_point_in_opposite_directions
    {P : Type} (canAvoid choosesFault rightUse : P → Prop) (deliberate unskilled : P)
    (control : canAvoid deliberate) (lacks : ¬ canAvoid unskilled)
    (intent : choosesFault deliberate) (unintended : ¬ choosesFault unskilled)
    (rectitude : ∀ p, rightUse p → ¬ choosesFault p) :
    (canAvoid deliberate ∧ ¬ rightUse deliberate) ∧
    (¬ canAvoid unskilled ∧ ¬ choosesFault unskilled) ∧
    ¬ (∀ p, canAvoid p → rightUse p) := by
  have misuse := fun h => rectitude deliberate h intent
  exact ⟨⟨control,misuse⟩,⟨lacks,unintended⟩,fun all => misuse (all deliberate control)⟩

/-- Qualified counsel for a particular end and counsel about living well
have different ranges. Their distinction does not impute a technical art
to every prudent person. The cases outside the two ranges test both directions. -/
theorem sound_counsel_for_a_particular_end_is_insufficient_for_sound_counsel_across_a_life
    {P C : Type} (technical life : C → Prop) (sound : P → C → Prop)
    (pilot prudent : P) (debt seamanship : C)
    (restricted : ∀ c, technical c → sound pilot c) (whole : ∀ c, life c → sound prudent c)
    (personal : life debt ∧ ¬ sound pilot debt) (specialist : technical seamanship ∧ ¬ sound prudent seamanship) :
    (¬ technical debt ∧ ¬ life seamanship) ∧ pilot ≠ prudent ∧
    ¬ (∀ p, (∀ c, technical c → sound p c) → ∀ c, life c → sound p c) ∧
    ¬ (∀ p, (∀ c, life c → sound p c) → ∀ c, technical c → sound p c) := by
  exact ⟨⟨fun h => personal.2 (restricted debt h),fun h => specialist.2 (whole seamanship h)⟩,
    fun eq => personal.2 (eq ▸ whole debt personal.1),
    fun all => personal.2 (all pilot restricted debt personal.1),
    fun all => specialist.2 (all prudent whole seamanship specialist.1)⟩

end Aquinas.MakingTheWorkAndChoosingHowToAct
