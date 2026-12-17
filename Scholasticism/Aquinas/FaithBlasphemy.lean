import Scholasticism.Aquinas.FaithApostasy

namespace Aquinas.FaithBlasphemy

/-- II-II.13.1, co.. An utterance attributing the negation of what a confession affirms is incompatible with the confession on that point. -/
theorem a_spoken_denial_can_reverse_what_faith_confesses
    {T : Type}
    (confessed denied : T → Prop)
    (perfection : T)
    (goodness : confessed perfection)
    (utterance : denied perfection) :
    ¬ (∀ t, confessed t → ¬ denied t) := fun concord => concord perfection goodness utterance

/-- II-II.13.2, co.. The conclusion about gravity in kind follows from what charity loves and from the account of spiritual life. -/
theorem derogation_from_the_good_loved_by_charity_opposes_its_principle
    {A G : Type}
    (derogates : A → G → Prop)
    (objectOfCharity : G → Prop)
    (opposesCharity mortalInKind : A → Prop)
    (deed : A)
    (divineGoodness : G)
    (derogation : derogates deed divineGoodness)
    (love : objectOfCharity divineGoodness)
    (opposition : ∀ a g, derogates a g → objectOfCharity g → opposesCharity a)
    (life : ∀ a, opposesCharity a → mortalInKind a) :
    mortalInKind deed := life deed (opposition deed divineGoodness derogation love)

/-- II-II.13.3, co.. If chosen detestation adds to dissent and expressing that detestation adds again, the third case exceeds the first by transitivity. -/
theorem expressed_detestation_compounds_two_aggravations
    {A : Type}
    (graver : A → A → Prop)
    (dissent detestation speech : A)
    (willAdds : graver detestation dissent)
    (speechAdds : graver speech detestation)
    (comparison : ∀ x y z, graver x y → graver y z → graver x z) :
    graver speech dissent := comparison speech detestation dissent speechAdds willAdds

/-- II-II.13.4, co.. Aquinas distinguishes sorrow for the punishment of a deed from disavowal of the deed itself. -/
theorem regret_for_a_penalty_does_not_entail_hatred_of_the_deed
    {A : Type}
    (regretsPenalty stillLovesDeed rejectsDeed : A → Prop)
    (a : A)
    (punishment : regretsPenalty a)
    (continuingAttachment : stillLovesDeed a)
    (incompatible : ∀ x, stillLovesDeed x → ¬ rejectsDeed x) :
    ¬ (∀ x, regretsPenalty x → rejectsDeed x) := fun h => incompatible a continuingAttachment (h a punishment)

end Aquinas.FaithBlasphemy
