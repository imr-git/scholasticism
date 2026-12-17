import Scholasticism.Aquinas.PersonalUnion
import Scholasticism.Aquinas.MoralEssenceOfGrace

namespace Aquinas.TheGiftOfUnionAndTheHabitOfGrace

/-- III.2.10 co. takes over I-II.110.1 on divine love and the good it causes. A gift beyond what this recipient can acquire by natural power can really be possessed. -/
theorem grace_as_the_free_divine_will_reaches_a_good_beyond_the_power_of_its_recipient {Recipient : Type}
    (christ : Recipient)
    (speciallyLoved freelyWilled receivesGood canProcure : Recipient → Prop)
    (favor : speciallyLoved christ)
    (will : ∀ r, speciallyLoved r → freelyWilled r)
    (effect : ∀ r, freelyWilled r → receivesGood r)
    (excess : ¬ canProcure christ) :
    receivesGood christ ∧ ¬ (∀ r, receivesGood r → canProcure r) := by
  have received := Aquinas.MoralEssenceOfGrace.divine_love_produces_a_good_in_the_recipient speciallyLoved freelyWilled receivesGood christ favor will effect
  exact ⟨received,fun principle => excess (principle _ received)⟩

/-- III.2.10 arg.1 and ad 1. Habitual grace is a received likeness and as a quality it is accidental. This classification licenses no transfer of the category of that gift to union with divinity itself in the person. -/
theorem a_participated_likeness_and_union_to_the_divine_person_are_distinct_gifts {Gift : Type}
    (habit union : Gift)
    (likeness accidental personal gratuitous : Gift → Prop)
    (quality : likeness habit ∧ accidental habit)
    (united : personal union ∧ ¬ accidental union)
    (free : gratuitous habit ∧ gratuitous union) :
    habit ≠ union ∧ gratuitous union ∧ ¬ (∀ g, gratuitous g → accidental g) := by
  exact ⟨fun eq => united.2 (eq ▸ quality.2),free.2,fun rule => united.2 (rule _ free.2)⟩

/-- III.2.10 arg.2 and ad 2, first reading of Col 2:9. Habitual grace has the soul for subject, while the free gift of union reaches the whole humanity. Apply the latter to the soul and body which constitute it. -/
theorem pauls_bodily_indwelling_reaches_both_constituents_without_extending_a_habit_to_the_body {Constituent : Type}
    (soul body : Constituent)
    (constituent united quality : Constituent → Prop)
    (whole : ∀ c, constituent c → united c)
    (parts : constituent soul ∧ constituent body)
    (habit : quality soul)
    (seat : ∀ c, quality c → c = soul)
    (different : body ≠ soul) :
    (united soul ∧ united body) ∧ quality soul ∧ ¬ quality body := by
  exact ⟨⟨whole _ parts.1,whole _ parts.2⟩,habit,fun h => different (seat _ h)⟩

/-- III.2.10 ad 2, second reading. Colossians 2:17 supplies the local contrast between prior signs and the reality signified. This reading concerns the mode of presence. It does not confine the reality of the Incarnation to a bodily part. -/
theorem the_body_in_colossians_can_designate_fulfillment_in_contrast_with_a_shadow {Case : Type}
    (rite christ : Case)
    (foretells fulfilled bodilyInThisReading : Case → Prop)
    (shadow : foretells rite ∧ ¬ fulfilled rite)
    (reality : fulfilled christ)
    (gloss : ∀ c, bodilyInThisReading c ↔ fulfilled c) :
    bodilyInThisReading christ ∧ ¬ bodilyInThisReading rite ∧ rite ≠ christ := by
  exact ⟨(gloss _).mpr reality,fun h => shadow.2 ((gloss _).mp h),fun eq => shadow.2 (eq ▸ reality)⟩

/-- III.2.10 ad 2, an interpretation attributed to some. The comparison with three dimensions enumerates presence by essence, presence and power, sanctifying grace, and personal union. A holy creature illustrates the limit of inferring the last mode from the second. -/
theorem the_three_modes_of_presence_distinguish_creatures_saints_and_the_incarnate_son {Subject : Type}
    (creature saint christ : Subject)
    (ordinary sanctified personal : Subject → Prop)
    (ordinaryCase : ordinary creature ∧ ¬ sanctified creature)
    (holy : ordinary saint ∧ sanctified saint ∧ ¬ personal saint)
    (incarnate : ordinary christ ∧ sanctified christ ∧ personal christ) :
    (¬ (∀ x, ordinary x → sanctified x) ∧ ¬ (∀ x, sanctified x → personal x)) ∧ personal christ := by
  exact ⟨⟨fun h => ordinaryCase.2 (h _ ordinaryCase.1),fun h => holy.2.2 (h _ holy.2.1)⟩,incarnate.2.2⟩

/-- III.2.10 s.c., co., and ad 3. Augustine compares the beginning of faith with the beginning of Christ’s existence. The common gratuity leaves a difference between the elevation of operation by habit and subsisting in the person of the Son. -/
theorem the_same_gratuitous_beginning_can_ground_different_kinds_of_union :
    ∃ (gift habit : Bool → Prop), gift false ∧ gift true ∧ habit false ∧ ¬ habit true := by
  obtain ⟨g,h,free,operation,personal,_⟩ := Aquinas.PersonalUnion.gratis_does_not_entail_habitually_mediated
  exact ⟨g,h,free false,free true,operation,personal⟩

end Aquinas.TheGiftOfUnionAndTheHabitOfGrace
