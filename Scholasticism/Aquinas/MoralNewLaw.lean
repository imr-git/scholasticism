import Scholasticism.Aquinas.MoralJudicialReasons

namespace Aquinas.MoralNewLaw

/-- I-II.106.1. The principal power of the New Law lies in the grace received by faith while a written instruction directs its reception and use. -/
theorem the_principal_element_of_the_new_law_is_inward
    {E : Type}
    (confersLife preparesUse principal secondary : E → Prop)
    (grace teaching : E)
    (inward : confersLife grace)
    (instruction : preparesUse teaching)
    (efficacy : ∀ x, confersLife x → principal x)
    (guidance : ∀ x, preparesUse x → secondary x) :
    principal grace ∧ secondary teaching := ⟨efficacy grace inward, guidance teaching instruction⟩

/-- I-II.106.2. Aquinas reads the distinction of letter and Spirit as applying even to evangelical instruction taken on its own. -/
theorem the_letter_alone_does_not_confer_the_grace_that_justifies
    {E : Type}
    (givesGrace justifies teachesPrecepts : E → Prop)
    (letter : E)
    (teaching : teachesPrecepts letter)
    (bareLetter : ¬ givesGrace letter)
    (life : ∀ x, justifies x → givesGrace x) :
    teachesPrecepts letter ∧ ¬ justifies letter := ⟨teaching, fun h => bareLetter (life letter h)⟩

/-- I-II.106.3. The experience of weakness under written instruction provides a pedagogical reason for the timing of the law of grace. -/
theorem the_earlier_law_prepares_recognition_of_the_need_for_grace
    {A : Type}
    (experiencesWeakness recognizesNeed disposedToReceive : A → Prop)
    (people : A)
    (history : experiencesWeakness people)
    (recognition : ∀ x, experiencesWeakness x → recognizesNeed x)
    (preparation : ∀ x, recognizesNeed x → disposedToReceive x) :
    disposedToReceive people := preparation people (recognition people history)

/-- I-II.106.4. Different degrees of participation in the same gift do not by themselves distinguish the laws governing two periods. -/
theorem variation_in_participation_does_not_imply_a_successor_law
    {S L D : Type}
    (lawOf : S → L)
    (degree : S → D)
    (a b : S)
    (sameRule : lawOf a = lawOf b)
    (varying : degree a ≠ degree b) :
    ¬ (∀ x y, degree x ≠ degree y → lawOf x ≠ lawOf y) := fun h => h a b varying sameRule

end Aquinas.MoralNewLaw
