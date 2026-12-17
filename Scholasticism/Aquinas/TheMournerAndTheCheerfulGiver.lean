import Scholasticism.Aquinas.MoralSorrowValue
import Scholasticism.Aquinas.HowAHumanWillConformsToTheDivineWill
import Scholasticism.Aquinas.WillingPermissionAndGoodsAttendantOnLoss

namespace Aquinas.TheMournerAndTheCheerfulGiver

/-- A sound perception and aversion in bodily pain attest natural
goodness. Honorable grief requires a right rational judgment and will. -/
theorem the_two_perfections_of_nature_do_not_by_themselves_supply_the_two_moral_premises
    {T : Type} (wound repentance : T) (senses recoils judges rejects honorable : T → Prop)
    (body : senses wound ∧ recoils wound) (noJudgment : ¬ judges wound)
    (discerns : judges repentance) (refuses : rejects repentance)
    (norm : ∀ t, judges t → rejects t → honorable t) :
    (∃ t, judges t ∧ rejects t ∧ honorable t) ∧
      ¬ (∀ t, senses t → recoils t → judges t ∧ rejects t) := by
  have right := MoralSorrowValue.right_judgment_and_will_make_sorrow_honorable
    judges rejects honorable repentance discerns refuses norm
  exact ⟨right,fun all => noJudgment (all wound body.1 body.2).1⟩

/-- The beatitude supplies the promised reward. The connection from
meriting that reward to moral worth is a separate theological premise. -/
theorem promised_consolation_can_witness_an_honorable_mourning
    {T : Type} (person : T) (mourns beatified meritsReward honorable : T → Prop)
    (included : mourns person ∧ beatified person)
    (promise : ∀ t, mourns t → beatified t → meritsReward t)
    (worthiness : ∀ t, meritsReward t → honorable t) :
    ∃ t, mourns t ∧ meritsReward t ∧ honorable t := by
  have reward := promise person included.1 included.2
  exact ⟨person,included.1,reward,worthiness person reward⟩

/-- Jacob fears a degree of distress that would exceed reason's direction.
A feared consequence can fail to occur and a grief can remain within measure. -/
theorem jacobs_fear_of_excess_does_not_condemn_every_mourner :
    ∃ feared excessive occurred regulated : Bool → Prop,
      (∀ t, excessive t → ¬ regulated t) ∧
      (feared true ∧ excessive true ∧ ¬ occurred true) ∧
      (occurred false ∧ regulated false ∧ ¬ excessive false) := by
  exact ⟨fun t => t = true,fun t => t = true,fun t => t = false,fun t => t = false,by decide⟩

/-- Both a giver reluctant to part with a gift and a penitent can be
sorrowful. Their objects make the corresponding appraisals diverge. -/
theorem the_reluctant_giver_and_the_penitent_grieve_at_different_objects
    {T : Type} (giver penitent : T) (grievesAtGood grievesAtFault withinReason reluctant upright : T → Prop)
    (gift : grievesAtGood giver) (wrong : grievesAtFault penitent ∧ withinReason penitent)
    (grudges : ∀ t, grievesAtGood t → reluctant t)
    (disorder : ∀ t, reluctant t → ¬ upright t)
    (discernment : ∀ t, grievesAtFault t → withinReason t → upright t) :
    (reluctant giver ∧ ¬ upright giver) ∧ upright penitent ∧ giver ≠ penitent := by
  have unwilling := grudges giver gift
  have a := disorder giver unwilling
  have b := discernment penitent wrong.1 wrong.2
  exact ⟨⟨unwilling,a⟩,b,fun e => a (e ▸ b)⟩

/-- The third objection would infer divine endorsement of the sinful act
from the fact that it occurs. Permission provides no such endorsement. -/
theorem rejecting_a_fault_that_occurs_under_permission_need_not_oppose_a_divine_command
    {T : Type} (fault : T) (occurs willsOccurrence willsAbsence authors permits humanRejects clashes : T → Prop)
    (actual : occurs fault) (notAuthor : ¬ authors fault)
    (production : ∀ e, willsOccurrence e → authors e)
    (prevention : ∀ e, willsAbsence e → ¬ occurs e) (permission : permits fault)
    (grief : humanRejects fault) (disagreement : ∀ e, humanRejects e → clashes e → willsOccurrence e) :
    (permits fault ∧ occurs fault ∧ humanRejects fault) ∧ ¬ clashes fault := by
  have status := Prima.permitting_a_fault_is_compatible_with_neither_willing_it_as_author_nor_willing_its_nonoccurrence
    T fault occurs willsOccurrence willsAbsence authors permits actual notAuthor production prevention permission
  exact ⟨⟨status.1.1,status.1.2,grief⟩,fun h => status.2 (Or.inl (disagreement fault grief h))⟩

/-- In the penal case the divine order of justice can be willed.
Conformity concerns assenting to that order even when the person
naturally shrinks from undergoing a loss. -/
theorem sorrow_at_a_penal_loss_can_coexist_with_willing_its_just_order
    {T : Type} (person : T) (justice order desiresLoss fulfills mourns : T → Prop)
    (assent : justice person ∧ order person) (aversion : ¬ desiresLoss person)
    (rightness : ∀ t, justice t → order t → fulfills t) (grief : mourns person) :
    (mourns person ∧ fulfills person) ∧ ¬ (∀ t, fulfills t → desiresLoss t) := by
  have acceptable := HowAHumanWillConformsToTheDivineWill.willing_justice_and_the_preservation_of_order_does_not_require_wishing_for_death_as_death
    person justice order desiresLoss fulfills assent aversion rightness
  exact ⟨⟨grief,acceptable.1⟩,acceptable.2⟩

end Aquinas.TheMournerAndTheCheerfulGiver
