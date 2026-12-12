import Scholasticism.Aquinas.ContinenceAndWill

namespace Aquinas.IncontinenceAndDeliberation

/-- II-II.156.1, co.. Aquinas’s distinction between bodily occasion and the direct source of incontinence permits strong passion resisted by the will. -/
theorem bodily_disposition_can_be_an_occasion_without_determining_choice
    {A : Type}
    (strongPassion followsPassion incontinent : A → Prop)
    (resistance : A)
    (occasion : strongPassion resistance)
    (choice : ¬ followsPassion resistance)
    (defect : ∀ a, incontinent a → followsPassion a) :
    ¬ (∀ a, strongPassion a → incontinent a) := fun h => choice (defect resistance (h resistance occasion))

/-- II-II.156.2, co.. The article distinguishes incontinence strictly so called from analogical language for an intense desire in accord with reason. -/
theorem a_figurative_use_of_unrestrained_desire_can_indicate_a_good_object
    {A : Type}
    (intenseDesire fittingObject strictIncontinence : A → Prop)
    (loveOfGood : A)
    (intensity : intenseDesire loveOfGood)
    (order : fittingObject loveOfGood)
    (reasoning : ∀ a, strictIncontinence a → ¬ fittingObject a) :
    ∃ a, intenseDesire a ∧ ¬ strictIncontinence a := ⟨loveOfGood, intensity, fun h => reasoning loveOfGood h order⟩

/-- II-II.156.3, co.. Aquinas compares intemperance and incontinence through the relative stability of the will’s adherence. -/
theorem a_settled_choice_can_mark_a_graver_disposition_than_a_passing_impulse
    {A : Type}
    (moreSettledInWrong graverDisposition : A → A → Prop)
    (habitual impulsive : A)
    (choice : moreSettledInWrong habitual impulsive)
    (measure : ∀ a c, moreSettledInWrong a c → graverDisposition a c) :
    graverDisposition habitual impulsive := measure habitual impulsive choice

/-- II-II.156.4, co.. Aquinas distinguishes disorder in the appetite itself from harm done to a neighbor in the resulting act. -/
theorem passion_and_resulting_harm_can_reverse_a_comparison_of_incontinence
    {A : Type}
    (graverByPassion graverByHarm : A → A → Prop)
    (lust anger : A)
    (passion : graverByPassion lust anger)
    (harm : graverByHarm anger lust)
    (asymmetry : ∀ a c, graverByHarm a c → ¬ graverByHarm c a) :
    ¬ (∀ a c, graverByPassion a c → graverByHarm a c) := fun h => asymmetry anger lust harm (h lust anger passion)

end Aquinas.IncontinenceAndDeliberation
