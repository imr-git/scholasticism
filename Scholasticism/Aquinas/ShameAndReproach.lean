import Scholasticism.Aquinas.PartsOfTemperance

namespace Aquinas.ShameAndReproach

/-- II-II.144.1, co.. Shame can deter wrongdoing although Aquinas takes its apprehension of possible disgrace to signify an incomplete disposition. -/
theorem a_praiseworthy_fear_need_not_be_a_perfected_virtue
    {A : Type}
    (praiseworthy presupposesUnsettledDisposition perfectedVirtue : A → Prop)
    (shame : A)
    (laudable : praiseworthy shame)
    (possibility : presupposesUnsettledDisposition shame)
    (perfection : ∀ a, perfectedVirtue a → ¬ presupposesUnsettledDisposition a) :
    ∃ a, praiseworthy a ∧ ¬ perfectedVirtue a := ⟨shame, laudable, fun h => perfection shame h possibility⟩

/-- II-II.144.2, co.. Aquinas distinguishes the voluntary wrong from the social reproach apprehended as hard to escape. -/
theorem fear_of_reproach_can_inhibit_an_act_otherwise_within_the_will
    {A : Type}
    (anticipatesReproach avoidsShamefulAct : A → Prop)
    (difficultToControlReproach : A → Prop)
    (act : A)
    (public : anticipatesReproach act)
    (difficulty : difficultToControlReproach act)
    (fear : ∀ a, anticipatesReproach a → difficultToControlReproach a → avoidsShamefulAct a) :
    avoidsShamefulAct act := fear act public difficulty

/-- II-II.144.3, co.. The greater force of an observer’s testimony can explain greater shame before that observer. -/
theorem the_weight_given_to_a_witness_matters_to_shame
    {P : Type}
    (greaterWeight greaterShameBefore : P → P → Prop)
    (judge passerby : P)
    (testimony : greaterWeight judge passerby)
    (significance : ∀ p q, greaterWeight p q → greaterShameBefore p q) :
    greaterShameBefore judge passerby := significance judge passerby testimony

/-- II-II.144.4, co.. Someone who discounts a wrong and someone who would shrink from it can both lack present fear of disgrace. -/
theorem the_absence_of_current_shame_can_have_opposite_explanations
    {P : Type}
    (feelsShameNow wouldBeAshamedIfGuilty : P → Prop)
    (virtuous shameless : P)
    (stable : ¬ feelsShameNow virtuous ∧ wouldBeAshamedIfGuilty virtuous)
    (indifference : ¬ feelsShameNow shameless ∧ ¬ wouldBeAshamedIfGuilty shameless) :
    (∃ p, ¬ feelsShameNow p ∧ wouldBeAshamedIfGuilty p) ∧ (∃ p, ¬ feelsShameNow p ∧ ¬ wouldBeAshamedIfGuilty p) := ⟨⟨virtuous, stable⟩, ⟨shameless, indifference⟩⟩

end Aquinas.ShameAndReproach
