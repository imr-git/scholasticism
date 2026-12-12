import Scholasticism.Aquinas.TertiaNativity
import Scholasticism.Aquinas.TertiaBaptismAndTemptation
import Scholasticism.Aquinas.TertiaPassion

namespace Aquinas.TheSubjectOfTheGospelAndTheRiteHeReceives

/-- III.27 pr. The prologue takes the incarnate Son as subject of the acts and sufferings in his own human history. Applying III.46.12 excludes the inference that if this subject suffers then he suffers in his divinity. -/
theorem the_son_acts_and_suffers_in_the_assumed_humanity_without_making_divinity_passible {Nature Person : Type}
    (word : Person)
    (human divine : Nature)
    (suffers : Person → Nature → Prop)
    (impassible : Nature → Prop)
    (flesh : suffers word human)
    (divinity : impassible divine)
    (condition : ∀ p n, suffers p n → ¬ impassible n) :
    (∃ n, suffers word n) ∧ ¬ (∀ p, (∃ n, suffers p n) → suffers p divine) := by
  obtain ⟨actual,no⟩ := Aquinas.Tertia.the_one_person_can_suffer_in_one_nature_while_the_other_is_impassible Person Nature word human divine suffers impassible flesh divinity condition
  exact ⟨actual,fun all => no (all word actual)⟩

/-- III.37 pr. applies Gal 5:3 to circumcision as a profession of the whole Law. The act of the sinless child can exemplify obedience while the liability professed extends to more than this one observance. -/
theorem the_circumcised_child_can_profess_the_law_without_personal_need_of_its_remedy {Person : Type}
    (christ : Person)
    (submitsToRite circumcised needsRemission modelsObedience owesWholeLaw : Person → Prop)
    (circumcision : submitsToRite christ)
    (actualRite : ∀ p, submitsToRite p → circumcised p)
    (sinless : ¬ needsRemission christ)
    (exampleRule : ∀ p, submitsToRite p → modelsObedience p)
    (paul : ∀ p, circumcised p → owesWholeLaw p) :
    (modelsObedience christ ∧ owesWholeLaw christ) ∧ ¬ (∀ p, owesWholeLaw p → needsRemission p) := by
  obtain ⟨model,innocent⟩ := Aquinas.Tertia.voluntary_observance_can_model_obedience_without_a_personal_need_for_remission Person christ submitsToRite needsRemission modelsObedience circumcision sinless exampleRule
  have owes := paul _ (actualRite _ circumcision)
  exact ⟨⟨model,owes⟩,fun all => innocent (all _ owes)⟩

/-- III.38 pr. Christ received John’s baptism. Aquinas therefore considers that rite before the event of Christ’s baptism. Distinguishing the recipient from the institutor prevents identifying two rites from the fact that Christ stands in both relations. -/
theorem the_rite_received_by_christ_cannot_be_identified_from_his_institution_of_another_baptism {Person Rite : Type}
    (christ : Person)
    (johns christian : Rite)
    (receives institutes : Person → Rite → Prop)
    (history : receives christ johns)
    (institution : institutes christ christian)
    (distinct : johns ≠ christian) :
    ¬ (∀ r s, receives christ r → institutes christ s → r = s) := by
  obtain ⟨r,s,received,instituted,separate⟩ := Aquinas.Tertia.the_rite_christ_receives_can_differ_from_the_one_he_institutes Person Rite christ johns christian receives institutes history institution distinct
  exact fun rule => separate (rule _ _ received instituted)

end Aquinas.TheSubjectOfTheGospelAndTheRiteHeReceives
