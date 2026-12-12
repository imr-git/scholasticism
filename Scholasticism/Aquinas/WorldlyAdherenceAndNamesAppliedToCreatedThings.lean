import Scholasticism.Aquinas.SubstantialGenerationAndTheMediationOfCreatedMovers
import Scholasticism.Lombard.Prologues

namespace Aquinas.Prima

/-- ST I. 65.1, co. The Master’s prologue and the object of devotion. -/
theorem a_worldly_adherents_title_for_the_tempter_and_pauls_parallel_about_the_belly_have_no_power_to_make_either_a_creator
    (Person Kind : Type)
    (god tempter belly : Person)
    (adherent : Kind)
    (worldly : Kind → Prop)
    (follows : Kind → Person → Prop)
    (calledGod madeWorld trueGod : Person → Prop)
    (distinctions : tempter ≠ god ∧ belly ≠ god)
    (attachment : worldly adherent ∧ follows adherent tempter)
    (title : ∀ a p, worldly p → follows p a → calledGod a)
    (creation : madeWorld god)
    (unique : ∀ a, madeWorld a → a = god)
    (divinity : ∀ a, trueGod a → madeWorld a)
    (paul : calledGod belly)
    : (calledGod tempter ∧ ¬ madeWorld tempter) ∧ (calledGod belly ∧ ¬ madeWorld belly) ∧ ¬ (∀ x, calledGod x → trueGod x) := by
  have h := Lombard.Prologues.being_called_god_of_this_age_on_account_of_the_worldly_who_follow_a_tempter_does_not_give_the_tempter_the_work_of_the_creator god tempter adherent worldly follows calledGod madeWorld trueGod distinctions.1 attachment.1 attachment.2 title creation unique divinity
  exact ⟨⟨h.1.1,h.1.2.1⟩,⟨paul,fun m => distinctions.2 (unique _ m)⟩,fun all => h.1.2.2 (all _ h.1.1)⟩

end Aquinas.Prima
