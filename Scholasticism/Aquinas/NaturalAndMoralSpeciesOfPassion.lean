import Scholasticism.Aquinas.MoralMeasuredPassion

namespace Aquinas.NaturalAndMoralSpeciesOfPassion

/-- I-II.24.4 arg. 1, co., ad 1. Two episodes of sorrow can share their
natural species while differing by their morally specifying objects.
The predicate for envy concerns the other's prosperity precisely as good. -/
theorem sharing_the_natural_kind_of_sorrow_does_not_imply_sharing_envys_moral_species
    {Act Object Kind : Type} (envy lament : Act) (prosperity : Object)
    (kind : Act → Kind) (envies sadAtGoodQuaGood defective : Act → Object → Prop)
    (othersGood : Object → Prop) (shared : kind envy = kind lament)
    (envious : envies envy prosperity)
    (specifies : ∀ a g, envies a g → sadAtGoodQuaGood a g ∧ othersGood g)
    (disorder : ∀ a g, sadAtGoodQuaGood a g → othersGood g → defective a g)
    (innocent : ¬ defective lament prosperity) :
    kind envy = kind lament ∧ defective envy prosperity ∧
    ¬ (∀ a b, kind a = kind b → (defective a prosperity ↔ defective b prosperity)) := by
  have defect := Aquinas.MoralMeasuredPassion.envy_has_a_disordered_formal_object
    envies sadAtGoodQuaGood defective othersGood envy prosperity envious specifies disorder
  exact ⟨shared, defect, fun all => innocent ((all envy lament shared).mp defect)⟩

/-- I-II.24.4 arg. 2, ad 2. The two directions of sensitive appetite
combine with the two actual values of its object. -/
theorem judging_pursuit_and_flight_requires_both_direction_and_the_objects_true_value :
    ∃ fitting : Bool → Bool → Prop,
      fitting true true ∧ fitting false false ∧ ¬ fitting true false ∧ ¬ fitting false true ∧
      ¬ (∀ approaches good, fitting approaches good ↔ approaches = true) := by
  exact ⟨fun approaches good => approaches = good, rfl, rfl, by decide, by decide,
    fun all => Bool.noConfusion ((all false false).mp rfl)⟩

/-- I-II.24.4 s.c., co. Fear of disgrace can be praiseworthy while being
an episode of passion. A settled virtuous habit is a further condition. -/
theorem praise_of_shame_does_not_require_every_praiseworthy_affection_to_be_a_virtue
    {State : Type} (shame : State) (fearsDisgrace ordered praised habit virtue : State → Prop)
    (fear : fearsDisgrace shame) (fitting : ordered shame)
    (praiseworthy : ∀ s, fearsDisgrace s → ordered s → praised s)
    (disposition : ∀ s, virtue s → habit s) (episode : ¬ habit shame) :
    praised shame ∧ ¬ virtue shame ∧ ¬ (∀ s, praised s → virtue s) := by
  have praise := praiseworthy shame fear fitting
  have lacks := fun h => episode (disposition shame h)
  exact ⟨praise, lacks, fun all => lacks (all shame praise)⟩

/-- I-II.24.4 arg. 3 and ad 3. Natural estimation under divine direction
supplies the likeness in a brute animal. Its own deliberation would be a
further requirement of moral agency in the strict sense at issue here. -/
theorem direction_by_natural_estimation_can_ground_a_likeness_without_rational_agency
    {Animal : Type} (brute : Animal) (estimates governed resembles deliberates moral : Animal → Prop)
    (instinct : estimates brute) (providence : ∀ x, estimates x → governed x)
    (likeness : ∀ x, estimates x → governed x → resembles x)
    (noCounsel : ¬ deliberates brute) (agency : ∀ x, moral x → deliberates x) :
    resembles brute ∧ ¬ moral brute ∧ ¬ (∀ x, resembles x → moral x) := by
  have similar := likeness brute instinct (providence brute instinct)
  have absent := fun h => noCounsel (agency brute h)
  exact ⟨similar, absent, fun all => absent (all brute similar)⟩

end Aquinas.NaturalAndMoralSpeciesOfPassion
