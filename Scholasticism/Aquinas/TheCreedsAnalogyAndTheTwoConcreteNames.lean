import Scholasticism.Aquinas.ConcretePredication
import Scholasticism.Lombard.AppropriationArguments
import Scholasticism.Lombard.HypostasisAndNatureArguments

namespace Aquinas.TheCreedsAnalogyAndTheTwoConcreteNames

/-- III.16.1 s.c. The "he" who takes the servant's form is the very
subject in God's form, on Aquinas's reading of Philippians 2. -/
theorem the_one_in_divine_form_is_the_one_who_takes_the_servants_form
    {P : Type} (word servant : P) (formOfGod formOfServant divine human : P → Prop)
    (subject : word = servant) (premise : formOfGod word ∧ formOfServant servant)
    (byDeity : ∀ p, formOfGod p → divine p) (byHumanity : ∀ p, formOfServant p → human p) :
    (∃ p, divine p ∧ human p) ∧ ¬ (∀ p, divine p → ¬ human p) := by
  have deity := byDeity word premise.1
  have humanity : human word := subject ▸ byHumanity servant premise.2
  exact ⟨⟨word, deity, humanity⟩, fun apart => apart word deity humanity⟩

/-- III.16.1 arg. 1 and ad 1. For a white musician the two concrete
names can meet accidentally. In the case of the Word the humanity is
his own nature. Joint predicability alone does not sort the two cases. -/
theorem the_musician_and_the_incarnate_subject_differ_in_the_ground_of_predication
    {P Form : Type} (musician son : P) (white musical divine human : Form)
    (has intrinsically : P → Form → Prop)
    (accidental : has musician white ∧ has musician musical ∧ ¬ intrinsically musician musical)
    (faith : intrinsically son divine ∧ intrinsically son human)
    (realized : ∀ p f, intrinsically p f → has p f) :
    (has son divine ∧ has son human) ∧
    (∃ p f g, has p f ∧ has p g ∧ ¬ intrinsically p g) ∧
    ¬ (∀ p, has p human → ¬ intrinsically p human) := by
  have h := realized son human faith.2
  exact ⟨⟨realized son divine faith.1, h⟩, ⟨musician, white, musical, accidental⟩,
    fun merely => merely son h faith.2⟩

/-- III.16.1 arg. 2, ad 2. Sharing a nature between persons and
sharing a person between natures provide opposite counterexamples to
two illicit identifications. -/
theorem sharing_one_nature_and_sharing_one_person_block_different_identity_rules
    {P N : Type} (father son : P) (divine human : N) (has : P → N → Prop)
    (fatherDivine : has father divine) (sonDivine : has son divine) (incarnate : has son human)
    (persons : father ≠ son) (natures : divine ≠ human) :
    ¬ (∀ n p q, has p n → has q n → p = q) ∧ ¬ (∀ p n m, has p n → has p m → n = m) := by
  have cases' := Aquinas.ConcretePredication.a_common_nature_does_not_identify_the_persons
    father son divine human has fatherDivine sonDivine incarnate persons natures
  obtain ⟨⟨n, p, q, hp, hq, diffP⟩, ⟨u, v, w, hv, hw, diffN⟩⟩ := cases'
  exact ⟨fun all => diffP (all n p q hp hq), fun all => diffN (all u v w hv hw)⟩

/-- III.16.1 arg. 3 and ad 3. Lombard I.31.4 gives the distinction
required by the creed's illustration. One embodied and animated person
does not make the abstract account of body the abstract account of soul. -/
theorem the_creeds_one_human_being_can_be_both_animated_and_bodily_without_identifying_its_parts
    {Part Nature Person : Type} (body soul : Part) (whole : Part → Person) (nature : Part → Nature)
    (bodily animated : Person → Prop) (one : whole body = whole soul) (different : nature body ≠ nature soul)
    (flesh : bodily (whole body)) (life : animated (whole soul)) :
    (∃ p, bodily p ∧ animated p) ∧ ¬ (∀ a b, whole a = whole b → nature a = nature b) := by
  have limit := Lombard.one_human_composite_does_not_equate_body_and_soul_in_nature
    body soul whole nature one different
  exact ⟨⟨whole body, flesh, one ▸ life⟩, limit⟩

/-- III.16.1 arg. 4 and ad 4. The predicate "man" in this sentence
is grounded in personal union. The Father's possession of the same
divine nature cannot distribute that predicate to every divine person. -/
theorem the_ground_in_personal_union_restricts_the_predicate_to_the_incarnate_subject
    {P N : Type} (father son : P) (deity : N) (has united : P → N → Prop) (human : P → Prop)
    (shared : ∀ p, has p deity) (assumed : united son deity)
    (proper : ∀ p, united p deity → p = son) (distinct : father ≠ son)
    (humanity : ∀ p, human p ↔ united p deity) :
    human son ∧ ¬ (∀ p, has p deity → human p) := by
  have limit := Lombard.the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis
    father son deity has united shared assumed proper distinct
  exact ⟨(humanity son).mpr assumed, fun all => limit.2 (fun p h => (humanity p).mp (all p h))⟩

/-- III.16.1 co. These are the proposals as distinguished by Aquinas.
The inputs record the disputed point of each proposal, independently of
the presence of a human appearance, dignity, or indwelling. -/
inductive Account where
  | apparentBody | ununitedSoulAndBody | godByParticipation | associatedSubjects | hypostaticUnion
  deriving DecidableEq
def hasRealHumanity : Account → Bool
  | .apparentBody | .ununitedSoulAndBody => false
  | _ => true
def hasNaturalDeity : Account → Bool
  | .godByParticipation => false
  | _ => true
def oneReferent : Account → Bool
  | .associatedSubjects => false
  | _ => true

theorem literal_predication_requires_both_true_terms_and_a_single_referent (a : Account) :
    ((hasRealHumanity a = true ∧ hasNaturalDeity a = true ∧ oneReferent a = true) ↔
      a = .hypostaticUnion) ∧
    (hasRealHumanity .associatedSubjects = true ∧ hasNaturalDeity .associatedSubjects = true ∧
      oneReferent .associatedSubjects = false) := by
  cases a <;> decide

end Aquinas.TheCreedsAnalogyAndTheTwoConcreteNames
