import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments
import Scholasticism.Aquinas.TheOldMansEyeAndTheSeparatedSoulsModeOfUnderstanding

namespace Aquinas.Prima

/-- ST I. 89.2, arg. 1 The perfection of a part inside its whole. -/
theorem the_greater_completeness_of_a_part_within_the_whole_can_coexist_with_less_immediate_access_to_a_separate_object
    (State : Type)
    (joined apart : State)
    (completion freedom : State → Nat)
    (whole : completion apart < completion joined)
    (occupation : freedom joined < freedom apart)
    : (completion apart < completion joined ∧ freedom joined < freedom apart) ∧ ¬ (∀ x y, completion x < completion y → freedom x ≤ freedom y) := by
  exact ⟨⟨whole,occupation⟩,fun all => by have h := all _ _ whole; omega⟩

/-- ST I. 89.2, arg. 2 The alleged exhaustion of cognitive media. -/
theorem exhausting_presence_and_abstraction_overlooks_a_communicated_likeness_that_does_not_require_either
    (Item : Type)
    (angel : Item)
    (present abstracted communicated represented : Item → Prop)
    (absences : ¬ present angel ∧ ¬ abstracted angel)
    (receipt : communicated angel)
    (likeness : ∀ x, communicated x → represented x)
    : (represented angel ∧ ¬ present angel ∧ ¬ abstracted angel) ∧ ¬ (∀ x, represented x → abstracted x) := by
  have h := likeness _ receipt
  exact ⟨⟨h,absences⟩,fun law => absences.2 (law _ h)⟩

/-- ST I. 89.2, arg. 3 The argument from attaining happiness automatically. -/
theorem natural_knowledge_of_a_separate_spirit_entails_beatitude_only_if_knowledge_of_any_such_spirit_suffices
    (Soul : Type)
    (person : Soul)
    (knowsAngel seesGod blessed : Soul → Prop)
    (angelic : knowsAngel person)
    (sight : ¬ seesGod person)
    (endCondition : ∀ s, blessed s → seesGod s)
    : (knowsAngel person ∧ ¬ blessed person) ∧ ¬ (∀ s, knowsAngel s → blessed s) := by
  have h := fun yes => sight (endCondition _ yes)
  exact ⟨⟨angelic,h⟩,fun law => h (law _ angelic)⟩

/-- ST I. 89.2, s. c. The three persons in Luke 16. -/
theorem the_rich_mans_awareness_and_his_recognition_of_abraham_and_lazarus_are_stronger_than_merely_being_a_departed_subject
    (Person : Type)
    (rich lazarus abraham : Person)
    (departed feelsPain aware : Person → Prop)
    (recognizes : Person → Person → Prop)
    (death : departed rich)
    (distress : feelsPain rich)
    (feeling : ∀ p, feelsPain p → aware p)
    (scene : recognizes rich lazarus ∧ recognizes rich abraham)
    (different : lazarus ≠ abraham)
    : (¬ (∀ p, departed p → ¬ aware p)) ∧ (∃ x y, x ≠ y ∧ recognizes rich x ∧ recognizes rich y) := by
  have known := Lombard.the_rich_mans_report_excludes_universal_insensibility_before_the_last_judgment rich departed feelsPain aware death distress feeling
  exact ⟨known.2,⟨lazarus,abraham,different,scene⟩⟩

/-- ST I. 89.2, co. Knowing oneself while united and while separated. -/
theorem the_two_states_of_the_same_mind_support_different_routes_to_knowledge_of_itself
    (State : Type)
    (joined apart : State)
    (byAct immediate selfKnown : State → Prop)
    (joinedMode : byAct joined ∧ ¬ immediate joined)
    (apartMode : immediate apart)
    (reflection : ∀ s, byAct s → selfKnown s)
    (presence : ∀ s, immediate s → selfKnown s)
    : (selfKnown joined ∧ selfKnown apart) ∧ joined ≠ apart ∧ ¬ (∀ s, selfKnown s → immediate s) := by
  have j := reflection _ joinedMode.1
  exact ⟨⟨j,presence _ apartMode⟩,fun eq => joinedMode.2 (eq.symm ▸ apartMode),fun law => joinedMode.2 (law _ j)⟩

/-- ST I. 89.2, co. A common measure and a superior measure. -/
theorem the_receivers_measure_can_make_its_natural_knowledge_of_a_peer_adequate_and_that_of_an_angel_deficient
    (Being : Type)
    (soul peer angel : Being)
    (sameGrade exceeds adequate deficient : Being → Being → Prop)
    (similar : sameGrade soul peer)
    (upper : exceeds angel soul)
    (matchRule : ∀ x y, sameGrade x y → adequate x y)
    (limitRule : ∀ x y, exceeds y x → deficient x y)
    (conflict : ∀ x y, deficient x y → ¬ adequate x y)
    : (adequate soul peer ∧ deficient soul angel) ∧ ¬ adequate soul angel ∧ peer ≠ angel := by
  have ranks := a_separated_soul_knows_its_peers_differently_from_angels Being soul peer angel sameGrade exceeds adequate deficient similar upper matchRule limitRule
  have less := conflict _ _ ranks.2
  exact ⟨ranks,less,fun eq => less (eq ▸ ranks.1)⟩

/-- ST I. 89.2, ad 1 A greater freedom in one respect. -/
theorem losing_completeness_as_a_part_can_remove_an_occupation_that_hinders_attention
    (State : Type)
    (joined apart : State)
    (occupied freeForAct : State → Prop)
    (completion : State → Nat)
    (present : occupied joined)
    (obstacle : ∀ s, occupied s → ¬ freeForAct s)
    (release : freeForAct apart)
    (whole : completion apart < completion joined)
    : (freeForAct apart ∧ ¬ freeForAct joined) ∧ completion apart < completion joined ∧ joined ≠ apart := by
  have blocked := obstacle _ present
  exact ⟨⟨release,blocked⟩,whole,fun eq => blocked (eq.symm ▸ release)⟩

/-- ST I. 89.2, ad 2 A likeness accommodated to its recipient. -/
theorem a_divinely_impressed_representation_can_be_sufficient_for_recognition_while_its_receiver_lacks_essential_comprehension
    (Form : Type)
    (image : Form)
    (impressed recognizes exact : Form → Prop)
    (receipt : impressed image)
    (indication : ∀ f, impressed f → recognizes f)
    (receiver : ¬ exact image)
    : (recognizes image ∧ ¬ exact image) ∧ ¬ (∀ f, impressed f → exact f) := by
  exact ⟨⟨indication _ receipt,receiver⟩,fun all => receiver (all _ receipt)⟩

/-- ST I. 89.2, ad 3 Two distinct limits on the conclusion about happiness. -/
theorem natural_recognition_of_an_angel_does_not_fulfil_either_perfect_angelic_knowledge_or_the_graced_vision_required_for_final_happiness
    (Soul : Type)
    (soul : Soul)
    (recognizesAngel perfectlyKnowsAngel vision receivesGrace finalHappiness : Soul → Prop)
    (naturalCase : recognizesAngel soul ∧ ¬ perfectlyKnowsAngel soul)
    (noGift : ¬ receivesGrace soul)
    (visionByGrace : ∀ s, vision s → receivesGrace s)
    (beatitude : ∀ s, finalHappiness s → vision s)
    : (recognizesAngel soul ∧ ¬ perfectlyKnowsAngel soul) ∧ ¬ vision soul ∧ ¬ finalHappiness soul := by
  have no := fun h => noGift (visionByGrace _ h)
  exact ⟨naturalCase,no,fun h => no (beatitude _ h)⟩

end Aquinas.Prima
