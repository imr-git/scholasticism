import Scholasticism.Aquinas.PersonalUnion
import Scholasticism.Lombard.Incarnation

namespace Aquinas.NaturalByBirthAndByCause

/-- III.2.12 arg.1, ad 1. The personal terminus determines to whom humanity is united. The divine nature is the active source and the union is present at the first instant of conception. The three predications are compatible. -/
theorem the_personal_terminus_and_natural_origin_of_a_gift_answer_different_questions {Gift : Type}
    (union : Gift)
    (personal fromDivine atConception naturalByOrigin : Gift → Prop)
    (termOfUnion : personal union)
    (source : fromDivine union)
    (beginning : atConception union)
    (usage : ∀ g, atConception g → naturalByOrigin g) :
    (personal union ∧ fromDivine union ∧ naturalByOrigin union) ∧ ¬ (∀ g, personal g → ¬ naturalByOrigin g) := by
  have birth := usage _ beginning
  exact ⟨⟨termOfUnion,source,birth⟩,fun incompatible => incompatible _ termOfUnion birth⟩

/-- III.2.12 s.c., co. Augustine’s Enchiridion 40 presents this gift as natural to this man in a qualified sense. The human nature is united from its beginning. The premise about exclusion of sin is expressly Augustine’s theological claim. -/
theorem the_grace_present_from_conception_can_preclude_sin_without_being_an_achievement {Person : Type}
    (christ : Person)
    (givesUnion fromBeginning canSin naturalByBirth : Person → Prop)
    (grace : givesUnion christ)
    (firstInstant : fromBeginning christ)
    (birth : ∀ p, givesUnion p → fromBeginning p → naturalByBirth p)
    (preservation : ∀ p, givesUnion p → ¬ canSin p) :
    naturalByBirth christ ∧ ¬ canSin christ := by
  exact ⟨birth _ grace firstInstant,preservation _ grace⟩

/-- III.2.12 co. The distinction applied to the two gifts bears on biblical uses of natural in Eph 2:3 and Wisdom 12:10. Those texts supply examples of the use of the word. Christ’s conception and his gifts are independent theological premises. -/
theorem both_habitual_grace_and_union_can_be_natural_from_birth_without_coming_from_human_principles :
    ∃ (fromBirth humanSource divineSource : Bool → Prop), (fromBirth false ∧ divineSource false ∧ ¬ humanSource false) ∧ (fromBirth true ∧ divineSource true ∧ ¬ humanSource true) := by
  obtain ⟨birth,human,divine,all,_⟩ := Aquinas.PersonalUnion.natural_from_birth_distinct_from_natural_by_cause
  exact ⟨birth,human,divine,all false,all true⟩

/-- III.2.12 arg.2 and ad 2. Absence of merit grounds calling the gift gratuitous. Its divine cause and presence in the recipient from birth ground the two qualified uses of natural. Disjointness would require counting the same respect twice. -/
theorem gratuitous_in_respect_of_merit_and_natural_in_respect_of_birth_can_coincide {Gift : Type}
    (union : Gift)
    (earned given birth divineSource : Gift → Prop)
    (merit : ¬ earned union)
    (free : ∀ g, ¬ earned g → given g)
    (history : birth union ∧ divineSource union) :
    (given union ∧ birth union ∧ divineSource union) ∧ ¬ (∀ g, given g → ¬ birth g) := by
  have gratuitous := free _ merit
  exact ⟨⟨gratuitous,history⟩,fun incompatible => incompatible _ gratuitous history.1⟩

/-- III.2.12 arg.3, ad 3, with Lombard III.10. Divine power as cause is common to the Trinity. The distinctive human birth belongs to the Son, who is the natural Son of God and of man. The grace of this union therefore leaves his natural sonship intact. -/
theorem a_common_divine_cause_does_not_make_the_graced_union_a_common_filial_condition {Person : Type}
    (word father : Person)
    (naturalSon adopted gracedUnion active : Person → Prop)
    (eternal : naturalSon word)
    (union : gracedUnion word)
    (adoption : ∀ p, adopted p → ¬ naturalSon p)
    (common : active word ∧ active father)
    (personal : ¬ gracedUnion father) :
    (gracedUnion word ∧ ¬ adopted word) ∧ ¬ (∀ p, active p → gracedUnion p) := by
  have son := Lombard.grace_of_union_does_not_make_the_son_adoptive word naturalSon adopted gracedUnion eternal union adoption
  exact ⟨son,fun rule => personal (rule _ common.2)⟩

/-- III.2.12 arg.3 and ad 3 on the side of humanity. What follows from human essence belongs to all who possess it. Given another human without personal union, that test excludes the essence as sufficient cause while leaving the distinctive birth intact. -/
theorem what_christ_has_from_his_particular_birth_need_not_belong_to_every_human_being {Person : Type}
    (christ other : Person)
    (human hasUnion bySpecies fromConception : Person → Prop)
    (both : human christ ∧ human other)
    (christology : hasUnion christ ∧ fromConception christ)
    (another : ¬ hasUnion other)
    (necessary : ∀ p, bySpecies p → ∀ q, human q → hasUnion q) :
    fromConception christ ∧ ¬ bySpecies christ := by
  exact ⟨christology.2,fun h => another (necessary _ h _ both.2)⟩

end Aquinas.NaturalByBirthAndByCause
