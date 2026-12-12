import Scholasticism.Aquinas.ObedienceAndCommand

namespace Aquinas.DisobedienceAndCharity

/-- II-II.105.1, co.. The classification of disobedience assumes that charity entails honoring the divine commandments. -/
theorem contempt_for_a_binding_divine_command_opposes_charity
    {A : Type}
    (defiesBindingCommand contraryToCharity graveByKind : A → Prop)
    (love : ∀ a, defiesBindingCommand a → contraryToCharity a)
    (spiritualLife : ∀ a, contraryToCharity a → graveByKind a) :
    ∀ a, defiesBindingCommand a → graveByKind a := fun a h => spiritualLife a (love a h)

/-- II-II.105.2, co.. A stronger debt of obedience grounds an ordering between breaches, allowing a difference of gravity. -/
theorem the_rank_of_the_commanding_authority_can_differentiate_disobedience
    {A : Type}
    (higherAuthority strongerDebt graverBreach : A → A → Prop)
    (higher lower : A)
    (authority : higherAuthority higher lower)
    (debt : ∀ a c, higherAuthority a c → strongerDebt a c)
    (blame : ∀ a c, strongerDebt a c → graverBreach a c) :
    graverBreach higher lower := blame higher lower (debt higher lower authority)

end Aquinas.DisobedienceAndCharity
