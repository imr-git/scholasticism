import Scholasticism.Aquinas.FaithUnbelief

namespace Aquinas.FaithHeresy

/-- II-II.11.1, co.. An avowed disciple who excludes a teaching of Christ supplies a counterexample to identifying profession with acceptance of everything handed down. -/
theorem selection_by_private_judgment_can_break_professed_fidelity
    {A T : Type}
    (professes : A → Prop)
    (handedDown : T → Prop)
    (accepts : A → T → Prop)
    (disciple : A)
    (teaching : T)
    (profession : professes disciple)
    (tradition : handedDown teaching)
    (selection : ¬ accepts disciple teaching) :
    ¬ (∀ x, professes x → (∀ t, handedDown t → accepts x t)) := fun h => selection (h disciple profession teaching tradition)

/-- II-II.11.2, co.. If assent to an article entails a further truth, denial of that truth is incompatible with assent to the article. -/
theorem a_consequence_can_bear_indirectly_on_an_article
    (article consequence : Prop)
    (connection : article → consequence)
    (denial : ¬ consequence) :
    ¬ article := fun h => denial (connection h)

/-- II-II.11.3, co.. Aquinas’s appeal to ecclesial mercy includes an interval during which someone under admonition can respond. -/
theorem seeking_correction_presupposes_time_for_an_answer
    {S : Type}
    (underAdmonition opportunityToRespond completedWithoutInterval : S → Prop)
    (firstNotice : S)
    (admonition : underAdmonition firstNotice)
    (mercy : ∀ s, underAdmonition s → opportunityToRespond s)
    (interval : ∀ s, opportunityToRespond s → ¬ completedWithoutInterval s) :
    ¬ completedWithoutInterval firstNotice := interval firstNotice (mercy firstNotice admonition)

/-- II-II.11.4, co.. Under the rule that charity seeks the spiritual good of every returning penitent, a previous relapse does not exclude the sincere penitent from penance. -/
theorem charity_extends_penance_to_the_returning_person
    {A : Type}
    (returned seeksSpiritualGood admitsToPenance relapsed : A → Prop)
    (penitent : A)
    (sincereReturn : returned penitent)
    (priorRelapse : relapsed penitent)
    (charity : ∀ x, returned x → seeksSpiritualGood x)
    (remedy : ∀ x, seeksSpiritualGood x → admitsToPenance x) :
    relapsed penitent ∧ admitsToPenance penitent := ⟨priorRelapse, remedy penitent (charity penitent sincereReturn)⟩

end Aquinas.FaithHeresy
