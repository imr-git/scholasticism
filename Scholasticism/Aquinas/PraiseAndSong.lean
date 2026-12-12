import Scholasticism.Aquinas.AdjurationAndAuthority

namespace Aquinas.PraiseAndSong

/-- II-II.91.1, co.. Aquinas assigns vocal praise an effect in the worshipper and the listener even under divine knowledge of the heart. -/
theorem spoken_praise_can_move_a_hearer_without_informing_god
    {A : Type}
    (heard stirsReverence informsGod : A → Prop)
    (praise : A)
    (audible : heard praise)
    (effect : ∀ a, heard a → stirsReverence a)
    (known : ¬ informsGod praise) :
    ∃ a, stirsReverence a ∧ ¬ informsGod a := ⟨praise, effect praise audible, known⟩

/-- II-II.91.2, co.. The suitability of a melody turns on the way it disposes a listener toward devotion. -/
theorem song_can_serve_the_end_of_praise_through_its_effect_on_affection
    {M : Type}
    (disposesToDevotion servesPraisesEnd suitableForWorship : M → Prop)
    (melody : M)
    (disposition : disposesToDevotion melody)
    (endOfPraise : ∀ m, disposesToDevotion m → servesPraisesEnd m)
    (fitness : ∀ m, servesPraisesEnd m → suitableForWorship m) :
    suitableForWorship melody := fitness melody (endOfPraise melody disposition)

end Aquinas.PraiseAndSong
