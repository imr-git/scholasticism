import Scholasticism.Aquinas.TemptationAndProvidence

namespace Aquinas.StudyAndDesireToKnow

/-- II-II.166.1, co.. Aquinas distinguishes knowledge as the immediate matter of study and the act guided through that knowledge. -/
theorem practical_study_immediately_seeks_the_knowledge_that_guides_an_act
    {K A : Type}
    (studiesFor : K → A → Prop)
    (directs : K → A → Prop)
    (inquiry : K)
    (work : A)
    (intention : studiesFor inquiry work)
    (practical : ∀ k a, studiesFor k a → directs k a) :
    ∃ k, studiesFor k work ∧ directs k work := ⟨inquiry, intention, practical inquiry work intention⟩

/-- II-II.166.2, co.. Aquinas applies Aristotle’s natural desire for knowledge to the secondary virtue moderating its pursuit. -/
theorem studiousness_shares_temperances_mode_of_governing_an_appetite
    {V : Type}
    (measuresDesireForKnowledge measuresNaturalAppetite alliedToTemperance : V → Prop)
    (studiousness : V)
    (discipline : measuresDesireForKnowledge studiousness)
    (desire : ∀ v, measuresDesireForKnowledge v → measuresNaturalAppetite v)
    (alliance : ∀ v, measuresNaturalAppetite v → alliedToTemperance v) :
    alliedToTemperance studiousness := alliance studiousness (desire studiousness discipline)

end Aquinas.StudyAndDesireToKnow
