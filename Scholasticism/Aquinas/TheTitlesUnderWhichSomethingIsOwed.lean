import Scholasticism.Aquinas.MoralVirtueSpecies
import Scholasticism.Aquinas.JusticeAsVirtue
import Scholasticism.Aquinas.JusticeAndProportion

namespace Aquinas.TheTitlesUnderWhichSomethingIsOwed

/-- Duties to God, to parents or country, and to a benefactor all render a
due. The three titles furnish three witnesses against uniqueness. -/
theorem religion_piety_and_gratitude_can_share_a_generic_due_while_differing_in_pairs
    {V T : Type} (renders : V → Prop) (title : V → T) (religion piety gratitude : V)
    (worship : renders religion) (honor : renders piety) (thanks : renders gratitude)
    (divineParental : title religion ≠ title piety) (divineGift : title religion ≠ title gratitude)
    (parentalGift : title piety ≠ title gratitude) :
    (renders religion ∧ renders piety ∧ renders gratitude) ∧
    (religion ≠ piety ∧ religion ≠ gratitude ∧ piety ≠ gratitude) ∧
    ¬ (∃ v, ∀ h, renders h → h = v) := by
  have family := MoralVirtueSpecies.a_common_due_admits_distinct_titles renders title piety gratitude honor thanks parentalGift
  refine ⟨⟨worship,family.1,family.2.1⟩,⟨fun eq => divineParental (congrArg title eq),
    fun eq => divineGift (congrArg title eq),family.2.2⟩,?_⟩
  rintro ⟨v,unique⟩
  exact family.2.2 ((unique piety honor).trans (unique gratitude thanks).symm)

/-- In the broad account every occasion of discharging a due is included.
The possibility of equivalent restitution adds a restriction. -/
theorem strict_justice_and_the_broader_rendering_of_a_due_have_different_extensions
    {A : Type} (renders equivalent strict : A → Prop) (payment honor : A)
    (criterion : ∀ a, strict a ↔ renders a ∧ equivalent a)
    (exchange : renders payment ∧ equivalent payment) (filial : renders honor ∧ ¬ equivalent honor) :
    (strict payment ∧ renders honor ∧ ¬ strict honor) ∧
    (∀ a, strict a → renders a) ∧ ¬ (∀ a, renders a → strict a) := by
  have excluded : ¬ strict honor := fun h => filial.2 ((criterion honor).mp h).2
  exact ⟨⟨(criterion payment).mpr exchange,filial.1,excluded⟩,
    fun a ha => ((criterion a).mp ha).1,fun all => excluded (all honor filial.1)⟩

/-- An act performed by a particular virtue can itself be directed by legal
justice to a further end. The identity of the token does not identify the
two habits or their proper ends. -/
theorem one_act_of_a_commanded_virtue_can_serve_legal_justice_under_a_distinct_end
    {V A E : Type} (endOf : V → E) (elicits commands : V → A → Prop) (serves : A → E → Prop)
    (legal particular : V) (a : A) (acts : elicits particular a) (command : commands legal a)
    (direction : ∀ v x, commands v x → serves x (endOf v)) (ends : endOf legal ≠ endOf particular) :
    (∃ x, elicits particular x ∧ commands legal x ∧ serves x (endOf legal)) ∧ legal ≠ particular :=
  ⟨⟨a,acts,command,direction legal a command⟩,
    JusticeAsVirtue.generality_of_direction_need_not_be_identity_of_every_habit endOf legal particular ends⟩

/-- A material difference between two exchanges remains compatible with a
single equivalent due. It therefore cannot supply a universal rule that
each new sort of thing exchanged requires a new virtue. -/
theorem different_goods_can_be_exchanged_under_one_title_of_equivalent_restitution
    {A G T : Type} (goods : A → G) (title : A → T) (first second : A) (equivalent : T)
    (different : goods first ≠ goods second) (one : title first = equivalent) (two : title second = equivalent) :
    (first ≠ second ∧ title first = title second) ∧ ¬ (∀ x y, title x = title y → goods x = goods y) := by
  have common := one.trans two.symm
  exact ⟨⟨fun eq => different (congrArg goods eq),common⟩,fun h => different (h first second common)⟩

/-- In I–II the difference in species is left for later. A comparison with
II–II shows what *additional* premise concerning the source of the goods
gives the distinction. The common predicate of rendering a due remains. -/
theorem the_later_distinction_of_distribution_and_exchange_uses_the_direction_of_the_due
    {R G : Type} (origin : R → G) (renders : R → Prop) (distribution exchange : R) (commonStock privateGoods : G)
    (whole : origin distribution = commonStock) (part : origin exchange = privateGoods) (different : commonStock ≠ privateGoods)
    (both : renders distribution ∧ renders exchange) :
    (renders distribution ∧ renders exchange) ∧ distribution ≠ exchange ∧
    ¬ (∀ x y, renders x → renders y → x = y) := by
  have distinction := JusticeAndProportion.distribution_and_exchange_have_different_directions_between_part_and_whole
    origin distribution exchange commonStock privateGoods whole part different
  exact ⟨both,distinction,fun one => distinction (one distribution exchange both.1 both.2)⟩

end Aquinas.TheTitlesUnderWhichSomethingIsOwed
