import Scholasticism.Aquinas.MoralVirtueSpecies
import Scholasticism.Aquinas.TheGoodAgentTheDefectiveActAndTheIncidentalEffect
import Scholasticism.Aquinas.TheTitlesUnderWhichSomethingIsOwed

namespace Aquinas.ThePleasuresOfTheTableAndOfPlay

inductive VirtueName where
  | courage | temperance | liberality | magnificence | magnanimity | loveOfHonor | meekness | friendliness | truthfulness | wit | justice
  deriving DecidableEq

/-- The cases name the object under the aspect specified in I–II.60.5.
An ordinary, gentle pleasure of another sense is the negative example. -/
inductive Case where
  | danger | food | sex | wealth | greatOutlay | honor | greatHonor | injury | pleasantCompany | selfDisclosure | play | exchange | gentleSensation
  deriving DecidableEq

def assigned : Case → Option VirtueName
  | .danger => some .courage
  | .food => some .temperance
  | .sex => some .temperance
  | .wealth => some .liberality
  | .greatOutlay => some .magnificence
  | .honor => some .loveOfHonor
  | .greatHonor => some .magnanimity
  | .injury => some .meekness
  | .pleasantCompany => some .friendliness
  | .selfDisclosure => some .truthfulness
  | .play => some .wit
  | .exchange => some .justice
  | .gentleSensation => none

def virtueList : List VirtueName := [.courage, .temperance, .liberality, .magnificence, .magnanimity, .loveOfHonor, .meekness, .friendliness, .truthfulness, .wit]

/-- Sharing the sensitive species of pleasure does not identify the virtue
governing it when the relation to reason changes. Apply the earlier result
to eating and playing; include the converse counterexample from exchange. -/
theorem one_passion_can_receive_different_measures_while_different_goods_share_an_exchange_title
    {A F T V X G D : Type} (passion : A → F) (measure : A → T) (virtue : A → V) (food play : A)
    (pleasure : passion food = passion play) (distinct : measure food ≠ measure play)
    (specifies : ∀ a b, virtue a = virtue b → measure a = measure b)
    (goods : X → G) (title : X → D) (house horse : X) (equivalent : D) (material : goods house ≠ goods horse)
    (first : title house = equivalent) (second : title horse = equivalent) :
    (passion food = passion play ∧ virtue food ≠ virtue play) ∧ (house ≠ horse ∧ title house = title horse) :=
  ⟨MoralVirtueSpecies.one_kind_of_passion_can_fall_under_several_virtues passion measure virtue food play pleasure distinct specifies,
    (TheTitlesUnderWhichSomethingIsOwed.different_goods_can_be_exchanged_under_one_title_of_equivalent_restitution
      goods title house horse equivalent material first second).1⟩

/-- Touch as it bears on the life of the individual and of the species gives
the common virtue of temperance. Abstinence and chastity qualify that common
account through the two different goods, and recreation has a different use. -/
theorem food_and_sex_share_temperance_while_play_has_another_measure_and_a_mild_sensation_no_separate_one :
    (Case.food ≠ .sex ∧ assigned .food = some .temperance ∧ assigned .sex = some .temperance) ∧
    (assigned .play = some .wit ∧ assigned .gentleSensation = none) := by decide

/-- A material increase alone need not alter a specific virtue. Adding the
aspect of an arduous enterprise changes what reason asks of the agent in
the examples of money and honor. -/
theorem an_increase_preserving_the_rational_aspect_can_leave_the_virtue_fixed_while_arduousness_changes_it :
    (∀ n m : Nat, n < m → (fun _ : Nat => assigned .wealth) n = (fun _ : Nat => assigned .wealth) m) ∧
    (assigned .wealth = some .liberality ∧ assigned .greatOutlay = some .magnificence) ∧
    (assigned .honor = some .loveOfHonor ∧ assigned .greatHonor = some .magnanimity) :=
  ⟨fun _ _ _ => rfl,by decide,by decide⟩

/-- Giving pleasure to another in serious interaction, making oneself known
in words and deeds, and recreation have three formally distinct offices. -/
theorem social_pleasure_manifestation_and_recreation_have_three_distinct_practical_offices :
    (assigned .pleasantCompany = some .friendliness ∧ assigned .selfDisclosure = some .truthfulness ∧ assigned .play = some .wit) ∧
    (assigned .pleasantCompany ≠ assigned .selfDisclosure ∧ assigned .selfDisclosure ≠ assigned .play ∧ assigned .pleasantCompany ≠ assigned .play) := by decide

/-- Treat the empirical and metaphysical premises of the fourth reply as
premises. A unique difficult aspect within the cited adverse passion can
coexist with two demanding goods having distinct practical measures. -/
theorem the_uniqueness_of_a_demanding_evil_within_one_passion_does_not_transfer_to_eligible_goods
    {O V : Type} (adverse attractive demanding : O → Prop) (governor : O → V) (first second : O)
    (adverseOne : ∀ x y, adverse x → demanding x → adverse y → demanding y → governor x = governor y)
    (a : attractive first ∧ demanding first) (b : attractive second ∧ demanding second) (diff : governor first ≠ governor second) :
    (∀ x y, adverse x → demanding x → adverse y → demanding y → governor x = governor y) ∧
    ¬ (∀ x y, attractive x → demanding x → attractive y → demanding y → governor x = governor y) :=
  ⟨adverseOne,fun same => diff (same first second a.1 a.2 b.1 b.2)⟩

/-- Count the ten examples in Aquinas's explicit list, keeping justice,
whose proper matter is operation, as the eleventh. Complete enumeration is
relative to this Aristotelian division. -/
theorem ten_virtues_about_passions_and_justice_exhaust_the_eleven_names_in_this_division :
    (virtueList.Nodup ∧ virtueList.length = 10) ∧
    (VirtueName.justice ∉ virtueList ∧ (virtueList ++ [VirtueName.justice]).length = 11) ∧
    (∀ v : VirtueName, v ∈ virtueList ∨ v = .justice) :=
  ⟨by decide,by decide,fun v => by cases v <;> decide⟩

/-- The Dionysian premise about efficacy is narrower than the claim about
the number of virtues. A privation can occur in an effect even though the
operative cause must have a positive perfection. -/
theorem an_effect_indexed_by_a_loss_cannot_exclude_all_goodness_from_what_causes_it
    {O : Type} (loss : O → Prop) (causes : O → O → Prop) (being actual perfect desirable good : O → Prop)
    (displacement : ∀ y, loss y → ∃ x, causes x y) (efficacy : ∀ x y, causes x y → being x)
    (esse : ∀ x, being x ↔ actual x) (act : ∀ x, actual x ↔ perfect x)
    (appetite : ∀ x, perfect x ↔ desirable x) (account : ∀ x, desirable x ↔ good x)
    (y : O) (adverse : loss y) : (∃ x, causes x y ∧ being x ∧ good x) ∧ ¬ (∀ x, causes x y → ¬ good x) := by
  have supported := Prima.the_cause_that_displaces_a_thing_from_its_due_condition_must_have_actuality_and_hence_some_goodness
    O loss causes being actual perfect desirable good displacement efficacy esse act appetite account y adverse
  obtain ⟨x,h,existsInAct,g⟩ := supported
  exact ⟨⟨x,h,existsInAct,g⟩,fun all => all x h g⟩

end Aquinas.ThePleasuresOfTheTableAndOfPlay
