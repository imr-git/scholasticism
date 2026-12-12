import Scholasticism.Aquinas.JosephsPaternityTheDavidicLineAndVirginConception

namespace Aquinas.TheLanguageOfBirthAndTheSignOfTwoNatures

/-- III.28.2, arg. 1. Ambrose’s phrase about opening the womb is read in the objection as the loss of virginal integrity. The conclusion depends on taking the scriptural expression in that exclusive sense. -/
theorem ambroses_language_of_opening_would_exclude_integrity_if_opening_could_only_mean_its_loss
    {E : Type}
    (calledOpening losesIntegrity virginBirth : E → Prop)
    (birth : E)
    (text : calledOpening birth)
    (reading : ∀ e, calledOpening e → losesIntegrity e)
    (incompatible : ∀ e, losesIntegrity e → ¬ virginBirth e) :
    ¬ virginBirth birth := incompatible _ (reading _ text)

/-- III.28.2, ad 1. Aquinas reads Ambrose with Bede on Luke 2:23. The legal expression can report the emergence of the child. A birth in which the child comes forth and integrity is retained satisfies that description and refutes its proposed exclusive meaning. -/
theorem bedes_distinction_allows_the_legal_description_of_the_firstborn_without_an_inference_to_the_loss_of_integrity
    {E : Type}
    (emerges calledOpening retainsIntegrity : E → Prop)
    (birth : E)
    (caseOfBirth : emerges birth ∧ retainsIntegrity birth)
    (legalUsage : ∀ e, emerges e → calledOpening e) :
    calledOpening birth ∧ ¬ (∀ e, calledOpening e → ¬ retainsIntegrity e) := by
  have title := legalUsage _ caseOfBirth.1
  exact ⟨title,fun all => all _ title caseOfBirth.2⟩

/-- III.28.2, arg. 2. The objector appeals to the ordinary exclusion of two bodies from the same place. The argument would exclude real embodiment from the reported passage only on the premise that the physical generalization admits no extraordinary case. -/
theorem an_apparent_objection_to_a_real_body_requires_a_universal_rule_about_what_a_real_body_can_do
    {B : Type}
    (realBody passesClosed : B → Prop)
    (body : B)
    (passage : passesClosed body)
    (rule : ∀ b, realBody b → ¬ passesClosed b) :
    ¬ realBody body := fun real => rule _ real passage

/-- III.28.2, ad 2. Birth from a woman signifies a true human body. In the account Aquinas accepts, the virgin birth also manifests divine agency. The two signs can belong to one event, so the second sign by itself cannot entail a merely apparent body. -/
theorem the_same_nativity_can_supply_evidence_for_true_humanity_and_for_divinity_under_different_descriptions
    {E : Type}
    (fromWoman virginal signsHumanity signsDivinity : E → Prop)
    (birth : E)
    (testimony : fromWoman birth ∧ virginal birth)
    (human : ∀ e, fromWoman e → signsHumanity e)
    (divine : ∀ e, virginal e → signsDivinity e) :
    (signsHumanity birth ∧ signsDivinity birth) ∧ ¬ (∀ e, signsDivinity e → ¬ signsHumanity e) := by
  have h := human _ testimony.1
  have d := divine _ testimony.2
  exact ⟨⟨h,d⟩,fun all => all _ d h⟩

/-- III.28.2, arg. 3. Gregory joins the closed doors after the resurrection to unchanged bodily nature and a changed condition of glory. The objection extends the example into a necessary condition of every comparable event. The conclusion before the Passion then follows from that additional condition. -/
theorem a_sign_gregory_reads_after_the_resurrection_cannot_be_reserved_to_glorified_bodies_by_that_example_alone
    {E : Type}
    (passage glorified : E → Prop)
    (easter nativity : E)
    (gregory : passage easter ∧ glorified easter)
    (restriction : ∀ e, passage e → glorified e)
    (passible : ¬ glorified nativity) :
    (passage easter ∧ glorified easter) ∧ ¬ passage nativity := ⟨gregory,fun proposed => passible (restriction _ proposed)⟩

/-- III.28.2, ad 3. Aquinas denies the proposed interim acquisition of subtlety or agility. Bodily endowments of glory derive from an overflow from the soul which he says was withheld before the Passion. Divine agency can account for the birth without positing that bodily endowment then. -/
theorem an_extraordinary_effect_before_the_passion_does_not_require_a_permanent_endowment_of_a_glorified_body
    {E : Type}
    (endowment overflow extraordinary divine : E → Prop)
    (birth : E)
    (dependence : ∀ e, endowment e → overflow e)
    (withheld : ¬ overflow birth)
    (agency : divine birth)
    (action : ∀ e, divine e → extraordinary e) :
    (extraordinary birth ∧ ¬ endowment birth) ∧ ¬ (∀ e, extraordinary e → endowment e) := by
  have done := action _ agency
  have lacks : ¬ endowment birth := fun h => withheld (dependence _ h)
  exact ⟨⟨done,lacks⟩,fun all => lacks (all _ done)⟩

/-- III.28.2, s. c.. The sermon Aquinas associates with Ephesus distinguishes ordinary nature from the birth it ascribes to grace. The reported birth and the preservation of integrity combine in the stated example. An observation confined to the ordinary domain cannot exclude the example without a further premise about its domain. -/
theorem the_sermon_at_ephesus_distinguishes_what_ordinary_birth_displays_from_what_the_sermon_attributes_to_grace
    {E : Type}
    (ordinary birth integrity : E → Prop)
    (mary : E)
    (sermon : birth mary ∧ integrity mary)
    (natural : ∀ e, ordinary e → birth e → ¬ integrity e) :
    (birth mary ∧ integrity mary) ∧ ¬ ordinary mary := ⟨sermon,fun h => natural _ h sermon.1 sermon.2⟩

end Aquinas.TheLanguageOfBirthAndTheSignOfTwoNatures
