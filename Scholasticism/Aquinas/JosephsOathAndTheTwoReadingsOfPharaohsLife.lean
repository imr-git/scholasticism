import Scholasticism.Aquinas.ReligiousHonorAndTheUseOfVisibleSignsDisputed
import Scholasticism.Lombard.OathObligationAndGraceArguments

namespace Aquinas.JosephsOathAndTheTwoReadingsOfPharaohsLife

/-- II–II.89.6 s.c., read with co. and ad 1, CT 42888–90.
    In the attestation reading of Genesis 42, Joseph names the ruler while
    he invokes the divine justice manifested in the ruler's office. -/
theorem naming_pharaoh_in_the_attestation_reading_leaves_his_divine_appointment_as_the_ground_of_reverence
    {Reading Reality : Type} (attestation : Reading) (ruler god : Reality)
    (names reveres : Reading → Reality) (forbiddenAsCreatureWorship : Reading → Prop)
    (words : names attestation = ruler) (focus : reveres attestation = god)
    (creature : ruler ≠ god) (prohibition : ∀ r, forbiddenAsCreatureWorship r → names r = reveres r) :
    (names attestation = ruler ∧ reveres attestation = god ∧
      ¬ forbiddenAsCreatureWorship attestation) ∧
      ¬ (∀ r, names r = ruler → forbiddenAsCreatureWorship r) := by
  have scope := Lombard.the_ruler_named_in_josephs_oath_can_differ_from_the_source_of_authority_revered_in_him
    attestation ruler god names reveres words focus creature
  have limitation := ReligiousHonorAndTheUseOfVisibleSignsDisputed.on_aquinass_reading_the_prohibition_turns_on_according_divine_reverence_to_the_creature_itself
    (fun r => names r = ruler) (fun r => names r = reveres r)
    forbiddenAsCreatureWorship attestation words scope.1.1 prohibition
  exact ⟨⟨limitation.1, scope.1.2, limitation.2⟩,
    fun all => limitation.2 (all attestation words)⟩

/-- II–II.89.6 co., CT 42889. Aquinas gives contestation and execration
    as two interpretations of the same form of words. On the first the
    prince's office witnesses divine justice. On the second the prince's
    welfare is put at the disposal of divine judgment. -/
theorem josephs_one_formula_admits_a_reading_by_the_justice_of_the_office_and_a_reading_by_pledging_the_rulers_welfare
    {Reading Formula Reality : Type} (attestation execration : Reading)
    (byPharaoh : Formula) (wordsOf : Reading → Formula) (ruler god welfare : Reality)
    (names reveres : Reading → Reality) (forbiddenAsCreatureWorship : Reading → Prop)
    (witness pledged : Reading → Reality → Prop) (pledgedToGod : Reading → Prop)
    (words : names attestation = ruler) (focus : reveres attestation = god)
    (creature : ruler ≠ god) (prohibition : ∀ r, forbiddenAsCreatureWorship r → names r = reveres r)
    (oneFormula : wordsOf attestation = byPharaoh ∧ wordsOf execration = byPharaoh)
    (divineWitness : witness attestation god) (conditionalPledge : pledged execration welfare)
    (judgment : pledgedToGod execration) (created : ¬ witness execration welfare)
    (simple : ¬ pledged attestation welfare) :
    (wordsOf attestation = wordsOf execration ∧ attestation ≠ execration) ∧
      (reveres attestation = god ∧ ¬ forbiddenAsCreatureWorship attestation) ∧
      (∃ r x, pledged r x ∧ pledgedToGod r ∧ ¬ witness r x) ∧
      (pledged execration welfare ∧ witness attestation god) := by
  have office := naming_pharaoh_in_the_attestation_reading_leaves_his_divine_appointment_as_the_ground_of_reverence
    attestation ruler god names reveres forbiddenAsCreatureWorship words focus creature prohibition
  have roles := Lombard.creation_can_be_pledged_to_god_in_an_oath_without_becoming_its_divine_witness
    attestation execration god welfare witness pledged pledgedToGod divineWitness conditionalPledge judgment created
  have different : attestation ≠ execration := fun same => simple (same.symm ▸ conditionalPledge)
  exact ⟨⟨oneFormula.1.trans oneFormula.2.symm, different⟩, office.1.2,
    roles.1, ⟨conditionalPledge, divineWitness⟩⟩

end Aquinas.JosephsOathAndTheTwoReadingsOfPharaohsLife
