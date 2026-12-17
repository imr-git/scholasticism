import Scholasticism.Aquinas.MoralJudicialLaw

namespace Aquinas.MoralJudicialReasons

/-- I-II.105.1. Chief leadership, selection for excellence and participation in selection combine monarchical, aristocratic and popular features. -/
theorem the_mosaic_polity_combines_three_features_of_government
    {C : Type}
    (chief qualifiedLeaders publicElection mixed : C → Prop)
    (polity : C)
    (moses : chief polity)
    (elders : qualifiedLeaders polity)
    (people : publicElection polity)
    (constitution : ∀ x, chief x → qualifiedLeaders x → publicElection x → mixed x) :
    mixed polity := constitution polity moses elders people

/-- I-II.105.2. A rule granting needy neighbors a share in produce preserves a common use alongside the holder’s special title. -/
theorem shared_use_can_qualify_private_holding
    {G : Type}
    (privatelyHeld reliefDue sharedUse : G → Prop)
    (produce : G)
    (holding : privatelyHeld produce)
    (assistance : reliefDue produce)
    (useRule : ∀ x, reliefDue x → sharedUse x) :
    privatelyHeld produce ∧ sharedUse produce := ⟨holding, useRule produce assistance⟩

/-- I-II.105.3. The precepts of Exodus extend a duty of merciful treatment to both travelers and resident newcomers. -/
theorem mercy_applies_to_passing_and_resident_strangers
    {P : Type}
    (traveling residentNewcomer owedMercy : P → Prop)
    (guest : P)
    (circumstance : traveling guest ∨ residentNewcomer guest)
    (transit : ∀ x, traveling x → owedMercy x)
    (residence : ∀ x, residentNewcomer x → owedMercy x) :
    owedMercy guest := circumstance.elim (transit guest) (residence guest)

/-- I-II.105.4. A child’s question about the household rite occasions instruction about the meaning of the observance. -/
theorem household_instruction_includes_explanation_of_the_passover
    {A : Type}
    (asksAboutRite callsForAccount teachesFaith : A → Prop)
    (occasion : A)
    (question : asksAboutRite occasion)
    (command : ∀ x, asksAboutRite x → callsForAccount x)
    (catechesis : ∀ x, callsForAccount x → teachesFaith x) :
    teachesFaith occasion := catechesis occasion (command occasion question)

end Aquinas.MoralJudicialReasons
