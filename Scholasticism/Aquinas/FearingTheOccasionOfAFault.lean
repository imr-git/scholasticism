import Scholasticism.Aquinas.MoralFearObjects
import Scholasticism.Aquinas.HopeAndFear

namespace Aquinas.FearingTheOccasionOfAFault

/-- The will is the proper cause of the fault as voluntary. Another person's
influence can make an occasion dangerous without determining consent. -/
theorem an_occasion_of_seduction_can_be_feared_while_fault_under_the_description_of_consent_is_within_ones_power
    {E : Type} (occasion consent : E) (voluntary easy feared influences : E → Prop)
    (will : voluntary consent) (control : ∀ x, voluntary x → easy x) (hard : ∀ x, feared x → ¬ easy x)
    (company : influences occasion) (danger : ∀ x, influences x → feared x) :
    (feared occasion ∧ ¬ feared consent) ∧ occasion ≠ consent ∧ ¬ (∀ x, influences x → voluntary x) := by
  have choice := MoralFearObjects.fault_as_voluntary_is_not_feared_as_external voluntary easy feared consent will control hard
  have exposed := danger occasion company
  exact ⟨⟨exposed, choice⟩, fun eq => choice (eq ▸ exposed),
    fun all => hard occasion exposed (control occasion (all occasion company))⟩

/-- Isaiah links the fault and the separation. Augustine supplies love
for the good at stake in chaste fear. Aquinas classifies the separation
as a penalty consequent on the fault. A cause and its consequence can
have different relations to fear. -/
theorem fearing_separation_as_a_penalty_does_not_transfer_fear_to_its_voluntary_cause
    {G E : Type} (divineGood : G) (fault separation : E) (valued : G → Prop) (loses : E → G → Prop)
    (feared penal whollyVoluntary : E → Prop) (causes : E → E → Prop)
    (grace : valued divineGood) (loss : loses separation divineGood)
    (chaste : ∀ e g, loses e g → valued g → feared e)
    (isaiah : causes fault separation) (reply : penal separation)
    (proper : whollyVoluntary fault) (control : ∀ e, whollyVoluntary e → ¬ feared e) :
    (causes fault separation ∧ penal separation ∧ feared separation) ∧ ¬ feared fault ∧
      ¬ (∀ a b, causes a b → feared b → feared a) := by
  have cutOff := HopeAndFear.fearing_separation_can_presuppose_loving_the_good valued loses feared separation divineGood grace loss chaste
  have distinct := control fault proper
  exact ⟨⟨isaiah, reply, cutOff⟩, distinct, fun all => distinct (all fault separation isaiah cutOff)⟩

/-- Present sorrow does not tell us whether the evil had appeared
arduous beforehand. Even among evils that cause grief upon arrival,
a future easy one defeats the proposed universal implication. -/
theorem changing_the_time_of_a_sorrowful_evil_does_not_by_itself_supply_the_difficulty_needed_for_fear
    {E : Type} (minor grave : E) (grievedWhenPresent arduous fearedInProspect : E → Prop)
    (sorrow : grievedWhenPresent minor ∧ grievedWhenPresent grave)
    (size : ¬ arduous minor ∧ arduous grave) (criterion : ∀ e, fearedInProspect e → arduous e)
    (prospect : fearedInProspect grave) :
    (grievedWhenPresent minor ∧ ¬ fearedInProspect minor) ∧ (grievedWhenPresent grave ∧ fearedInProspect grave) ∧
      ¬ (∀ e, grievedWhenPresent e → fearedInProspect e) := by
  have exception_ := fun h : fearedInProspect minor => size.1 (criterion minor h)
  exact ⟨⟨sorrow.1,exception_⟩, ⟨sorrow.2,prospect⟩, fun all => exception_ (all minor sorrow.1)⟩

/-- Paul's confidence about the Galatians places his trust in the Lord.
The article also allows the good of virtue to be attainable through
one's own action. These two routes do not give fear of voluntary fault
by merely interchanging hope and fear. -/
theorem hope_for_a_virtuous_act_can_admit_an_internal_route_even_when_the_feared_evil_requires_an_external_one
    {O : Type} (own other : O) (bySelf throughAnother attainable desiredArduousGood hoped external feared : O → Prop)
    (ownAct : bySelf own ∧ ¬ external own) (pauline : throughAnother other)
    (routes : ∀ x, bySelf x ∨ throughAnother x → attainable x)
    (goods : desiredArduousGood own ∧ desiredArduousGood other)
    (desire : ∀ x, desiredArduousGood x → attainable x → hoped x) (difficulty : ∀ x, feared x → external x) :
    (hoped own ∧ ¬ feared own) ∧ (throughAnother other ∧ hoped other) ∧ ¬ (∀ x, hoped x → external x) := by
  have mine := desire own goods.1 (routes own (Or.inl ownAct.1))
  have assisted := desire other goods.2 (routes other (Or.inr pauline))
  exact ⟨⟨mine,fun h => ownAct.2 (difficulty own h)⟩, ⟨pauline,assisted⟩, fun all => ownAct.2 (all own mine)⟩

/-- The time of the fault and the source of the feared disgrace explain
why shame can concern a deed already committed. The link between deed
and disgrace does not make both of them the proper object of fear. -/
theorem future_disgrace_can_be_the_object_of_shame_after_a_freely_chosen_deed
    {E : Type} (deed disgrace : E) (past future voluntary external feared : E → Prop) (follows : E → E → Prop)
    (done_ : past deed ∧ voluntary deed) (reproach : future disgrace ∧ external disgrace ∧ follows disgrace deed)
    (risk : ∀ x y, future x → external x → follows x y → feared x)
    (times : ∀ x, future x → ¬ past x) (choice : ∀ x, voluntary x → ¬ feared x) :
    (past deed ∧ ¬ feared deed) ∧ (future disgrace ∧ feared disgrace) ∧ deed ≠ disgrace := by
  have later := risk disgrace deed reproach.1 reproach.2.1 reproach.2.2
  exact ⟨⟨done_.1,choice deed done_.2⟩, ⟨reproach.1,later⟩, fun eq => times disgrace reproach.1 (eq ▸ done_.1)⟩

/-- From the earlier distinction of the two kinds of shame, the past
deed can be the occasion of shame while a prospective reproach from
others supplies what is feared in that shame. -/
theorem the_two_kinds_of_shame_allow_the_fear_after_a_deed_to_take_a_reproach_from_others_as_its_object
    {A E : Type} (proposed past : A) (reproach : E) (before after blush shame : A → Prop)
    (fearedByReasonOf : A → E → Prop) (external : E → Prop)
    (next : before proposed) (done_ : after past) (prospect : ∀ a, before a → blush a)
    (memory : ∀ a, after a → shame a) (times : ∀ a, after a → ¬ before a)
    (others : external reproach) (risk : ∀ a, after a → shame a → fearedByReasonOf a reproach) :
    (blush proposed ∧ shame past ∧ proposed ≠ past) ∧
      ∃ e, external e ∧ fearedByReasonOf past e := by
  have pair := MoralFear.shame_at_what_is_done_and_fear_of_disgrace before after blush shame proposed past next done_ prospect memory times
  exact ⟨pair,⟨reproach,others,risk past done_ pair.2.1⟩⟩

/-- The text speaks of a strong inclination. Two possible responses to
the same company exhibit the further premise required to infer consent. -/
theorem a_strong_external_inclination_can_be_common_to_two_possible_responses_with_different_consents :
    ∃ pressure consent : Bool → Prop,
      (∀ response, pressure response) ∧ consent true ∧ ¬ consent false ∧
      ¬ (∀ response, pressure response → consent response) := by
  refine ⟨fun _ => True, fun response => response = true, fun _ => trivial, rfl, by decide, ?_⟩
  intro all
  exact (by decide : false ≠ true) (all false trivial)

end Aquinas.FearingTheOccasionOfAFault
