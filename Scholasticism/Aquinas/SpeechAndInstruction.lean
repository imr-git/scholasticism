import Scholasticism.Aquinas.SpeechAcrossLanguages

namespace Aquinas.SpeechAndInstruction

/-- II-II.177.1, co.. The gifts are ordered to hearers. A speaker may make words intelligible while failing to move listeners to act on the subject taught. -/
theorem speaking_a_common_language_does_not_exhaust_the_gift_of_teaching
    {S : Type}
    (intelligible movesToAct fulfillsEveryAim : S → Prop)
    (speech : S)
    (understood : intelligible speech)
    (unmoved : ¬ movesToAct speech)
    (fullAim : ∀ s, fulfillsEveryAim s → movesToAct s) :
    ∃ s, intelligible s ∧ ¬ fulfillsEveryAim s := ⟨speech, understood, fun h => unmoved (fullAim speech h)⟩

/-- II-II.177.2, co.. Aquinas permits a woman to instruct privately while excluding her from public ecclesial teaching. The exclusion enters as his historical premise about authorization. -/
theorem a_restriction_on_public_office_does_not_entail_incapacity_for_private_instruction
    {P : Type}
    (privateTeachingGift authorizedPublicly mayTeachAssembly : P → Prop)
    (womanTeacher : P)
    (privateGift : privateTeachingGift womanTeacher)
    (historicalRestriction : ¬ authorizedPublicly womanTeacher)
    (officeRule : ∀ p, mayTeachAssembly p → authorizedPublicly p) :
    ∃ p, privateTeachingGift p ∧ ¬ mayTeachAssembly p := ⟨womanTeacher, privateGift, fun h => historicalRestriction (officeRule womanTeacher h)⟩

end Aquinas.SpeechAndInstruction
