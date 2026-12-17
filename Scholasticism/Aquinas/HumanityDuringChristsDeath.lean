import Scholasticism.Aquinas.TertiaRedemption
import Scholasticism.Aquinas.HumanSoul
import Scholasticism.Lombard.DeathAndPersonalUnionArguments

namespace Aquinas.Tertia

/-- ST III.50.4 s.c. [49136]. Living and animate are genera of the
sensitive animal and the human. The contrary argument removes the genus
during the death of Christ's body. -/
theorem removal_of_bodily_life_excludes_the_human_under_the_order_of_genera
    {Stage : Type} (triduum : Stage) (human animal alive : Stage → Prop)
    (species : ∀ t, human t → animal t) (genus : ∀ t, animal t → alive t)
    (death : ¬ alive triduum) :
    ¬ animal triduum ∧ ¬ human triduum := by
  have noAnimal : ¬ animal triduum := fun h => death (genus triduum h)
  exact ⟨noAnimal, fun h => noAnimal (species triduum h)⟩

/-- ST III.50.4 arg.1, co. and ad 1 [49133, 49137–49138] and Lombard
III.22 c.1. Retaining each personally assumed part suffices for Lombard's
Christological use of "man". Aquinas adds actual formal union as required
for the unqualified human predicate. The qualified expression "dead man"
tracks the same subject from its living state into genuine separation. -/
theorem aquinas_requires_animation_where_lombard_relies_on_continuing_personal_assumption_during_death
    {Stage Part : Type} (living triduum : Stage) (soul flesh : Part)
    (heldByWord : Stage → Part → Prop) (informs humanAbsolutely : Stage → Prop)
    (assumed : Lombard.ManByAssumption heldByWord soul flesh living)
    (retained : ∀ p, heldByWord living p → heldByWord triduum p)
    (formerlyHuman : humanAbsolutely living)
    (essential : ∀ t, humanAbsolutely t → informs t)
    (death : ¬ informs triduum) :
    Lombard.ManByAssumption heldByWord soul flesh triduum ∧ ¬ humanAbsolutely triduum ∧
      (humanAbsolutely living ∧ living ≠ triduum ∧ ¬ informs triduum) ∧
      ¬ (∀ t, Lombard.ManByAssumption heldByWord soul flesh t → humanAbsolutely t) := by
  obtain ⟨continuing, separation, different, _⟩ :=
    Lombard.the_word_retains_both_assumed_parts_while_death_ends_their_union_with_each_other
      living triduum soul flesh heldByWord informs assumed retained (essential living formerlyHuman) death
  have notAbsolutely := death_excludes_actual_human_composition_during_the_interval
    Stage triduum informs humanAbsolutely separation essential
  exact ⟨continuing, notAbsolutely, ⟨formerlyHuman, different, separation⟩,
    fun transfer => notAbsolutely (transfer triduum continuing)⟩

/-- ST III.50.4 arg.2, co., ad 2 [49134, 49137, 49139]. Hugh's different
ground equates the soul with the human being. The reply permits a person
to be designated by the principal part, illustrated with a city's ruler.
ST I.75.4 supplies the counterexample to identity from embodied sensation. -/
theorem a_person_may_be_named_through_the_intellectual_soul_without_being_that_soul_alone
    {Being Act : Type} (peter soul : Being) (sight : Act)
    (carries : Being → Act → Prop) (principal names : Being → Being → Prop)
    (sees : carries peter sight) (soulAlone : ¬ carries soul sight)
    (principalPart : principal soul peter) (designation : ∀ x y, principal x y → names x y) :
    names soul peter ∧ peter ≠ soul ∧ ¬ (∀ x y, names x y → x = y) := by
  have different := Aquinas.Prima.the_subject_of_sensation_is_more_than_the_soul_alone
    Being Act peter soul sight carries sees soulAlone
  have named := designation soul peter principalPart
  exact ⟨named, different, fun identity => different (identity soul peter named).symm⟩

/-- ST III.50.4 arg.3 and ad 3 [49135, 49140]. For an ordained priest the
character belongs to the soul. Aquinas argues all the more for Christ, the
source of priesthood, without attributing a received priestly character to him. -/
theorem the_persistence_of_priesthood_does_not_supply_the_missing_union_of_soul_and_body
    {Person Stage : Type} (ordinary christ : Person) (triduum : Stage)
    (character priest source : Person → Prop) (informs humanAbsolutely : Stage → Prop)
    (retainsCharacter : character ordinary) (office : ∀ p, character p → priest p)
    (origin : source christ) (greaterReason : ∀ p q, priest p → source q → priest q)
    (separation : ¬ informs triduum) (essential : ∀ t, humanAbsolutely t → informs t) :
    priest ordinary ∧ priest christ ∧ ¬ humanAbsolutely triduum ∧
      ¬ (priest christ → humanAbsolutely triduum) := by
  have persists := office ordinary retainsCharacter
  have christPriest := greaterReason ordinary christ persists origin
  have notHuman := death_excludes_actual_human_composition_during_the_interval
    Stage triduum informs humanAbsolutely separation essential
  exact ⟨persists, christPriest, notHuman, fun consequence => notHuman (consequence christPriest)⟩

end Aquinas.Tertia
