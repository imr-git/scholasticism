import Scholasticism.Aquinas.CharityAndTheStateOfPerfection

namespace Aquinas.EpiscopalOffice

/-- II-II.185.1, co.. Aquinas distinguishes the work for the benefit of others from the dignity and advantages accompanying the office. -/
theorem desiring_pastoral_service_and_desiring_its_honor_have_different_objects
    {P : Type}
    (wantsService wantsRank wantsEveryAccompaniment : P → Prop)
    (candidate : P)
    (endOfOffice : wantsService candidate)
    (motive : ¬ wantsRank candidate)
    (inclusion : ∀ p, wantsEveryAccompaniment p → wantsRank p) :
    ∃ p, wantsService p ∧ ¬ wantsEveryAccompaniment p := ⟨candidate, endOfOffice, fun h => motive (inclusion candidate h)⟩

/-- II-II.185.2, co.. Aquinas distinguishes seeking rule oneself from responding to charity and a legitimate summons to office. -/
theorem a_duty_to_accept_can_arise_from_anothers_authorized_command
    {P : Type}
    (summoned beneficial oughtToAccept selfSeeking : P → Prop)
    (candidate : P)
    (appointment : summoned candidate)
    (publicGood : beneficial candidate)
    (humility : ¬ selfSeeking candidate)
    (obligation : ∀ p, summoned p → beneficial p → oughtToAccept p) :
    oughtToAccept candidate ∧ ¬ selfSeeking candidate := ⟨obligation candidate appointment publicGood, humility⟩

/-- II-II.185.3, co.. Aquinas directs an elector to the utility of the particular church and distinguishes that criterion from a reward for personal goodness. -/
theorem fitness_for_a_particular_church_need_not_follow_the_order_of_absolute_holiness
    {P : Type}
    (holier betterForChurch : P → P → Prop)
    (first second : P)
    (personalComparison : holier first second)
    (localComparison : betterForChurch second first)
    (asymmetry : ∀ a b, betterForChurch a b → ¬ betterForChurch b a) :
    ¬ (∀ a b, holier a b → betterForChurch a b) := fun h => asymmetry second first localComparison (h first second personalComparison)

/-- II-II.185.4, co.. Aquinas’s criteria distinguish a wish for solitude from authorized release or a grave impediment to service. -/
theorem desire_for_contemplative_quiet_does_not_cancel_a_binding_pastoral_charge
    {P : Type}
    (wishesQuiet stillBound mayDepart : P → Prop)
    (bishop : P)
    (desire : wishesQuiet bishop)
    (obligation : stillBound bishop)
    (releaseRule : ∀ p, mayDepart p → ¬ stillBound p) :
    ∃ p, wishesQuiet p ∧ ¬ mayDepart p := ⟨bishop, desire, fun h => releaseRule bishop h obligation⟩

/-- II-II.185.5, co.. Aquinas makes the duty of personal presence turn on the flock’s need under the obligation of pastoral care. -/
theorem leaving_a_flock_depends_on_whether_its_care_can_be_supplied
    {C : Type}
    (needsPersonalPresence sufficientlyCoveredAtAbsence lawfulAbsence : C → Prop)
    (crisis : C)
    (dependence : needsPersonalPresence crisis)
    (coverage : ∀ c, needsPersonalPresence c → ¬ sufficientlyCoveredAtAbsence c)
    (duty : ∀ c, lawfulAbsence c → sufficientlyCoveredAtAbsence c) :
    ¬ lawfulAbsence crisis := fun h => coverage crisis dependence (duty crisis h)

/-- II-II.185.6, co.. Aquinas allows private possession where renunciation is neither vowed nor required by the pastoral office itself. -/
theorem an_episcopal_undertaking_does_not_of_itself_include_a_vow_of_poverty
    {P : Type}
    (vowedPoverty officeRequiresPoverty obligedToRenounce : P → Prop)
    (bishop : P)
    (noVow : ¬ vowedPoverty bishop)
    (office : ¬ officeRequiresPoverty bishop)
    (grounds : ∀ p, obligedToRenounce p → vowedPoverty p ∨ officeRequiresPoverty p) :
    ¬ obligedToRenounce bishop := fun h => (grounds bishop h).elim noVow office

/-- II-II.185.7, co.. Aquinas distinguishes the bishop’s administration of earmarked property from ownership of private property. -/
theorem administration_of_ecclesiastical_goods_differs_from_ownership_of_private_goods
    {G : Type}
    (entrusted privatelyOwned freelyDisposable : G → Prop)
    (churchFund personalGood : G)
    (trust : entrusted churchFund)
    (ownership : privatelyOwned personalGood)
    (earmarked : ∀ g, entrusted g → ¬ freelyDisposable g) :
    privatelyOwned personalGood ∧ ¬ freelyDisposable churchFund := ⟨ownership, earmarked churchFund trust⟩

/-- II-II.185.8, co.. Aquinas distinguishes the continuance of a prior observance from dispensation when a practice obstructs the new pastoral obligation. -/
theorem compatible_religious_observances_can_survive_an_appointment_to_episcopal_office
    {A : Type}
    (formerlyBound compatible retained : A → Prop)
    (practice : A)
    (priorObligation : formerlyBound practice)
    (harmony : compatible practice)
    (continuity : ∀ a, formerlyBound a → compatible a → retained a) :
    ∃ a, formerlyBound a ∧ retained a := ⟨practice, priorObligation, continuity practice priorObligation harmony⟩

end Aquinas.EpiscopalOffice
