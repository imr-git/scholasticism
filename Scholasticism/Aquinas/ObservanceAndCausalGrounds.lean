import Scholasticism.Aquinas.SignsAndForeknowledge

namespace Aquinas.ObservanceAndCausalGrounds

/-- II-II.96.1, co.. The selected argument challenges an alleged means of acquiring science when it neither causes understanding nor has divine institution as a sign. -/
theorem the_claim_to_learn_by_looking_at_an_arbitrary_figure_lacks_both_proposed_grounds
    {S : Type}
    (naturallyTeaches divinelyInstituted grounded : S → Prop)
    (figure : S)
    (alternatives : ∀ s, grounded s → naturallyTeaches s ∨ divinelyInstituted s)
    (noInstruction : ¬ naturallyTeaches figure)
    (noInstitution : ¬ divinelyInstituted figure) :
    ¬ grounded figure := fun h => (alternatives figure h).elim noInstruction noInstitution

/-- II-II.96.2, co.. Aquinas permits the use of a natural cause for an effect within its causal power. -/
theorem using_a_natural_cause_for_its_proper_effect_differs_from_arbitrary_signification
    {C E : Type}
    (hasPower mayUseAsCause : C → E → Prop)
    (remedy : C)
    (effect : E)
    (properEffect : hasPower remedy effect)
    (legitimate : ∀ c e, hasPower c e → mayUseAsCause c e) :
    ∃ c, hasPower c effect ∧ mayUseAsCause c effect := ⟨remedy, properEffect, legitimate remedy effect properEffect⟩

/-- II-II.96.3, co.. A custom assigning fortune to an occurrence cannot gain divine authority merely from having been instituted by people. -/
theorem a_lucky_day_claim_needs_a_ground_for_its_alleged_signification
    {S : Type}
    (customary divinelyGiven dulyInstitutedOmen : S → Prop)
    (day : S)
    (custom : customary day)
    (absence : ¬ divinelyGiven day)
    (condition : ∀ s, dulyInstitutedOmen s → divinelyGiven s) :
    ¬ (∀ s, customary s → dulyInstitutedOmen s) := fun h => absence (condition day (h day custom))

/-- II-II.96.4, co.. An inscription can contain sacred words yet be used with trust in an irrelevant manner of fastening it. -/
theorem sacred_words_do_not_license_every_use_of_an_inscription
    {A : Type}
    (containsSacredWords trustsInFastening appropriate : A → Prop)
    (inscription : A)
    (textOfPrayer : containsSacredWords inscription)
    (misplaced : trustsInFastening inscription)
    (criterion : ∀ a, trustsInFastening a → ¬ appropriate a) :
    ¬ (∀ a, containsSacredWords a → appropriate a) := fun h => criterion inscription misplaced (h inscription textOfPrayer)

end Aquinas.ObservanceAndCausalGrounds
