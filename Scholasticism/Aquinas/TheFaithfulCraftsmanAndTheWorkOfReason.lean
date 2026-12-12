import Scholasticism.Aquinas.MoralIntellectualVirtues
import Scholasticism.Aquinas.JusticeAsVirtue

namespace Aquinas.TheFaithfulCraftsmanAndTheWorkOfReason

/-- A maker's craft can be assessed from the product while a different
assessment turns on how the maker disposed of it. The common technical
assessment consequently does not determine the moral one. -/
theorem equal_work_can_receive_equal_craft_assessment_although_only_one_maker_acts_faithfully
    {P W S : Type} (workOf : P → W) (quality : W → S) (assessment : P → S)
    (faithful : P → Prop) (first second : P) (criterion : ∀ p, assessment p = quality (workOf p))
    (equalWork : quality (workOf first) = quality (workOf second))
    (keptWord : faithful first) (brokeWord : ¬ faithful second) :
    assessment first = assessment second ∧ first ≠ second ∧
    ¬ (∀ p q, assessment p = assessment q → (faithful p ↔ faithful q)) := by
  have equal := MoralIntellectualVirtues.craft_is_assessed_by_the_work workOf quality assessment first second criterion equalWork
  exact ⟨equal,fun h => brokeWord (h ▸ keptWord),fun all => brokeWord ((all first second equal).mp keptWord)⟩

/-- The geometer who is glad and the one who is angry are assessed by the
same demonstration. The proof's soundness is tested by its premises and
inference and is independent of the sign of the geometer's emotion. -/
theorem changing_the_geometers_emotion_can_preserve_the_truth_demonstrated
    (conclusion : Prop) (ground : Prop) (given : ground) (proofStep : ground → conclusion) :
    let soundAt := fun (_glad : Bool) => ground ∧ (ground → conclusion)
    soundAt true ∧ soundAt false ∧ (∀ mood, soundAt mood → conclusion) :=
  ⟨⟨given,proofStep⟩,⟨given,proofStep⟩,fun _ h => h.2 h.1⟩

/-- What a trained person deliberately does can depart from the rule of the
art. The first reply tests the attribution by comparing a knower who lies. -/
theorem a_defective_work_by_an_artisan_and_a_lie_by_a_knower_do_not_proceed_from_their_rules
    {A : Type} (trained followsArt adequate knows speaksFromKnowledge saysTrue : A → Prop)
    (error lie : A) (craftsman : trained error) (defect : ¬ adequate error)
    (artRule : ∀ a, followsArt a → adequate a)
    (knowledge : knows lie) (falseReport : ¬ saysTrue lie)
    (truthRule : ∀ a, speaksFromKnowledge a → saysTrue a) :
    (trained error ∧ ¬ followsArt error) ∧ (knows lie ∧ ¬ speaksFromKnowledge lie) ∧
    ¬ (∀ a, trained a → followsArt a) ∧ ¬ (∀ a, knows a → speaksFromKnowledge a) := by
  have fails := fun h => defect (artRule error h)
  have falsehood := fun h => falseReport (truthRule lie h)
  exact ⟨⟨craftsman,fails⟩,⟨knowledge,falsehood⟩,fun all => fails (all error craftsman),fun all => falsehood (all lie knowledge)⟩

/-- Fulfilling an obligation to deliver suitable work is a good exercise
on the part of the maker. Knowing the craft does not supply the faithful
will, and faithful will does not supply the technical skill. -/
theorem doing_what_is_owed_requires_both_fidelity_and_skill_in_the_contract_for_a_work
    {A : Type} (skill faithful delivers accords good : A → Prop) (fulfilled defect apprentice : A)
    (both : skill fulfilled ∧ faithful fulfilled) (owes : ∀ a, skill a → faithful a → delivers a)
    (rational : ∀ a, delivers a → accords a) (criterion : ∀ a, accords a → good a)
    (insufficient : skill defect ∧ ¬ faithful defect) (honesty : ∀ a, delivers a → faithful a)
    (technical : ∀ a, delivers a → skill a) (learning : faithful apprentice ∧ ¬ skill apprentice) :
    (delivers fulfilled ∧ good fulfilled) ∧ ¬ delivers defect ∧
    (∀ a, delivers a → skill a ∧ faithful a) ∧ ¬ (∀ a, skill a → delivers a) ∧
    ¬ (∀ a, faithful a → delivers a) := by
  have due := owes fulfilled both.1 both.2
  have right := JusticeAsVirtue.giving_the_other_person_what_is_due_makes_the_operation_good delivers accords good fulfilled due rational criterion
  have fails := fun h => insufficient.2 (honesty defect h)
  exact ⟨⟨due,right⟩,fails,fun a h => ⟨technical a h,honesty a h⟩,fun all => fails (all defect insufficient.1),
    fun all => learning.2 (technical apprentice (all apprentice learning.1))⟩

inductive Exercise where | syllogism | grammaticalSentence | counting | measuring | building | contemplation deriving DecidableEq
inductive Work where | rationalConstruction | bodilyProduct | noConstructedWork deriving DecidableEq

def work : Exercise → Work
  | .syllogism | .grammaticalSentence | .counting | .measuring => .rationalConstruction
  | .building => .bodilyProduct
  | .contemplation => .noConstructedWork

/-- The verbal analogy rests on constructing something. Mere speculation
need not have a construction as its end. Comparing dignity is a further
question which cannot turn an intellectual construction into a bodily product. -/
theorem constructing_a_syllogism_and_measuring_can_share_an_analogy_with_craft_without_a_bodily_product :
    (∀ e, work e = .rationalConstruction → work e ≠ .bodilyProduct) ∧
    (work .syllogism = work .grammaticalSentence ∧ work .counting = work .measuring) ∧
    work .syllogism = .rationalConstruction ∧ work .building = .bodilyProduct ∧
    work .contemplation ≠ work .syllogism ∧ work .contemplation ≠ work .building := by
  exact ⟨fun _ eq h => (by decide : Work.rationalConstruction ≠ .bodilyProduct) (eq.symm.trans h),
    ⟨rfl,rfl⟩,rfl,rfl,by decide,by decide⟩

end Aquinas.TheFaithfulCraftsmanAndTheWorkOfReason
