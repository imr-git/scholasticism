import Scholasticism.Aquinas.MoralDelightCauses
import Scholasticism.Aquinas.TheRivalPotterAndTheAdmiredSinger

namespace Aquinas.TheRivalAndTheRemedy

/-- I-II.32.7 s.c., co. A shared craft disposes to goodwill, while a
direct obstruction can make the rival unwelcome. Granting the two
distinct grounds refutes the extension to unqualified delight. -/
theorem the_same_craft_can_ground_pleasure_even_when_competition_defeats_unqualified_welcome
    {P F : Type} (p q : P) (craft : F) (has : P → F → Prop)
    (united benevolent obstructs resents competes gladAsLike rejectsAsRival : P → P → Prop)
    (shared : has p craft ∧ has q craft)
    (unity : ∀ x y f, has x f → has y f → united x y)
    (kinship : ∀ x y, united x y → benevolent x y)
    (loss : obstructs q p) (feeling : ∀ x y, obstructs y x → resents x y)
    (competition : competes p q)
    (pleasure : ∀ x y, united x y → gladAsLike x y)
    (trade : ∀ x y, competes x y → obstructs y x)
    (aversion : ∀ x y, obstructs y x → rejectsAsRival x y) :
    (benevolent p q ∧ resents p q) ∧ (gladAsLike p q ∧ rejectsAsRival p q) ∧
    ¬ (∀ x y, gladAsLike x y → ¬ rejectsAsRival x y) := by
  have goodwill := TheRivalPotterAndTheAdmiredSinger.the_rival_potters_can_have_a_ground_of_goodwill_and_a_distinct_ground_of_quarrel
    p q craft has united benevolent obstructs resents shared unity kinship loss feeling
  have rival := MoralDelightCauses.likeness_and_competition united competes gladAsLike
    (fun x y => obstructs y x) rejectsAsRival p q (unity p q craft shared.1 shared.2)
    competition pleasure trade aversion
  exact ⟨goodwill.1,rival,fun all => all p q rival.1 rival.2⟩

/-- I-II.32.7 arg. 3 and ad 3. Repeating the same food can cross a
measure of bodily good without any change in the kind of food. -/
theorem the_same_kind_of_portion_can_first_restore_a_measure_and_then_exceed_it :
    ∃ need portion : Nat, 0 < portion ∧ portion = need ∧ need < portion + portion ∧
      ¬ (∀ k, 0 < k → k * portion ≤ need) := by
  refine ⟨2,2,by decide,rfl,by decide,?_⟩
  exact fun all => (by decide : ¬ (2 * 2 ≤ (2 : Nat))) (all 2 (by decide))

/-- I-II.32.7 arg. 2, ad 2. A medicine can be opposed to a present
distress while suiting the sufferer. The comparison has two objects. -/
theorem a_pleasure_can_contrariate_the_affliction_and_suit_the_person_in_affliction
    {P A : Type} (p : P) (relief : A) (suffers : P → Prop) (opposedToDistress : A → Prop)
    (restores suits seeks : P → A → Prop) (distress : suffers p)
    (contrary : opposedToDistress relief) (medicinal : restores p relief)
    (fitting : ∀ x a, restores x a → suits x a) (desire : ∀ x a, suffers x → suits x a → seeks x a) :
    (opposedToDistress relief ∧ suits p relief ∧ seeks p relief) ∧
    ¬ (∀ x a, opposedToDistress a → ¬ suits x a) := by
  have fit := fitting p relief medicinal
  exact ⟨⟨contrary,fit,desire p relief distress fit⟩,fun all => all p relief contrary fit⟩

/-- I-II.32.7 arg. 1, ad 1. Those of different rank can share in a
common activity; a ruler's satisfaction in benefiting others need not
depend on finding rank inequality itself pleasurable. -/
theorem ruling_and_being_ruled_can_differ_in_rank_while_sharing_an_activity :
    ∃ (rank : Bool → Nat) (participates benefits pleasedByService : Bool → Prop),
      rank false < rank true ∧ (participates true ∧ participates false) ∧
      (benefits true ∧ pleasedByService true) ∧
      ¬ (∀ x y, participates x → participates y → rank x = rank y) := by
  refine ⟨fun p => if p then 1 else 0,fun _ => True,fun p => p = true,fun p => p = true,
    by decide,⟨trivial,trivial⟩,⟨rfl,rfl⟩,?_⟩
  exact fun all => (by decide : (0 : Nat) ≠ 1) (all false true trivial trivial)

/-- I-II.32.7 ad 2. The argument for preferring bodily relief requires
a remedy fitted to the particular distress. It does not order every
bodily good above every act of understanding. -/
theorem a_remedy_preferred_during_distress_supplies_no_fixed_ranking_of_bodily_and_intellectual_pleasures :
    ∃ (distressed : Bool → Prop) (bodily intellectual : Bool → Nat),
      (distressed false ∧ intellectual false < bodily false) ∧
      (¬ distressed true ∧ bodily true < intellectual true) ∧ ¬ (∀ p, intellectual p ≤ bodily p) := by
  refine ⟨fun p => p = false,fun p => if p then 1 else 2,fun p => if p then 3 else 1,
    ⟨rfl,by decide⟩,⟨by decide,by decide⟩,?_⟩
  exact fun all => (by decide : ¬ ((3 : Nat) ≤ 1)) (all true)

end Aquinas.TheRivalAndTheRemedy
