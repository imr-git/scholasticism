import Scholasticism.Aquinas.ForceConsentAndFear

namespace Aquinas.DesireAttentionAndIgnorance

/-- I–II.6.7 arg. 1, co. and ad 1. Fear concerns an evil repugnant in itself. Desire tends toward what appears suitable. -/
theorem the_common_genus_of_passion_does_not_transfer_the_effect_of_fear_to_desire {Passion : Type}
    (fear desire : Passion)
    (passion directedToGood repugnant : Passion → Prop)
    (commonKind : passion fear ∧ passion desire)
    (evil : repugnant fear)
    (good : directedToGood desire)
    (suitable : ∀ p, directedToGood p → ¬ repugnant p) :
    passion fear ∧ passion desire ∧ repugnant fear ∧ ¬ repugnant desire ∧ ¬ (∀ p, passion p → repugnant p) := by
  have no := suitable desire good
  exact ⟨commonKind.1, commonKind.2, evil, no, fun all => no (all desire commonKind.2)⟩

/-- I–II.6.7 arg. 2 and ad 2. The incontinent person now wants what was previously rejected. The fearful agent still rejects the loss in itself. -/
theorem a_reversal_of_an_earlier_resolution_differs_from_a_present_refusal {Good Time : Type}
    (earlier now : Time)
    (object : Good)
    (wants rejects : Time → Good → Prop)
    (resolution : rejects earlier object)
    (change : wants now object)
    (opposition : ∀ t g, rejects t g → ¬ wants t g) :
    ¬ wants earlier object ∧ ¬ rejects now object ∧ earlier ≠ now := by
  have old := opposition earlier object resolution
  exact ⟨old, fun r => opposition now object r change, fun same => old (same ▸ change)⟩

/-- I–II.6.7 s.c. The inference begins with the stated sorrow and desert of pity or pardon. It concerns the act under the aspect of desire. -/
theorem the_marks_of_the_involuntary_in_damascene_exclude_the_described_case_of_desire {Act : Type}
    (a : Act)
    (involuntary sorrow pardonOrPity : Act → Prop)
    (damascene : ∀ x, involuntary x → sorrow x ∧ pardonOrPity x)
    (enjoyment : ¬ sorrow a)
    (noTitle : ¬ pardonOrPity a) :
    ¬ involuntary a ∧ ¬ (sorrow a ∨ pardonOrPity a) := by
  exact ⟨fun h => enjoyment (damascene a h).1, fun h => h.elim enjoyment noTitle⟩

/-- I–II.6.7 co. The general argument applies while there is an actual exercise of will. -/
theorem desire_that_inclines_present_willing_excludes_opposition_under_that_description {Act : Type}
    (a : Act)
    (desired inclined opposed involuntary : Act → Prop)
    (attraction : ∀ x, desired x → inclined x)
    (agreement : ∀ x, inclined x → ¬ opposed x)
    (contrary : ∀ x, involuntary x → opposed x)
    (desire : desired a) :
    inclined a ∧ ¬ involuntary a := by
  exact ⟨attraction a desire, Aquinas.MoralVoluntary.concupiscence_inclines_toward_the_object desired inclined opposed involuntary a attraction agreement contrary desire⟩

/-- I–II.6.7 arg. 3 and ad 3. Under the properly human description, total loss takes away both predicates. A due consideration may instead be within the person’s power. -/
theorem total_loss_of_rational_use_differs_from_the_omission_of_an_available_consideration {Time : Type}
    (lost distracted : Time)
    (reason voluntary involuntary due possible attending attributable : Time → Prop)
    (total : ¬ reason lost)
    (willRule : ∀ t, voluntary t → reason t)
    (oppositeRule : ∀ t, involuntary t → reason t)
    (occasion : due distracted)
    (capacity : possible distracted)
    (absent : ¬ attending distracted)
    (omissions : ∀ t, due t → possible t → ¬ attending t → attributable t) :
    (¬ voluntary lost ∧ ¬ involuntary lost) ∧ attributable distracted ∧ ¬ attending distracted := by
  have omission := Aquinas.OmissionAndElicitedWilling.the_opportunity_for_consideration_can_make_inattention_itself_imputable distracted due possible attending attributable occasion capacity absent omissions
  exact ⟨⟨fun h => total (willRule lost h), fun h => total (oppositeRule lost h)⟩, omission.1, absent⟩

/-- I–II.6.8 arg. 1, co. and common reply. Negligence in acquiring due knowledge meets the omission rule. -/
theorem ignorance_of_a_binding_norm_can_be_voluntary_through_failure_to_learn {Time : Type}
    (occasion : Time)
    (due possible learns attributable : Time → Prop)
    (unqualifiedExcuse : Time → Prop)
    (office : due occasion)
    (able : possible occasion)
    (neglect : ¬ learns occasion)
    (omissions : ∀ t, due t → possible t → ¬ learns t → attributable t)
    (noExcuse : ∀ t, attributable t → ¬ unqualifiedExcuse t) :
    attributable occasion ∧ ¬ unqualifiedExcuse occasion := by
  have h := Aquinas.OmissionAndElicitedWilling.the_opportunity_for_consideration_can_make_inattention_itself_imputable occasion due possible learns attributable office able neglect omissions
  exact ⟨h.1, noExcuse occasion h.1⟩

/-- I–II.6.8 arg. 2 and common reply. Present error can proceed from voluntary inattention due to passion or habit. -/
theorem an_error_of_election_need_not_make_the_fault_involuntary_without_qualification {Act : Type}
    (act : Act)
    (sin error avoidable involuntary : Act → Prop)
    (instanceA : sin act)
    (proverb : ∀ a, sin a → error a)
    (omission : avoidable act)
    (attribution : ∀ a, avoidable a → ¬ involuntary a) :
    (sin act ∧ error act ∧ ¬ involuntary act) ∧ ¬ (∀ a, error a → involuntary a) := by
  have e := proverb act instanceA
  have no := attribution act omission
  exact ⟨⟨instanceA, e, no⟩, fun all => no (all act e)⟩

/-- I–II.6.8 arg. 3, co. and common reply. The concomitant circumstance was unknown in acting but would have been accepted if known. -/
theorem an_unknown_description_can_be_nonvoluntary_without_being_repugnant_to_the_will {Description : Type}
    (circumstance : Description)
    (known actuallyWilled wouldChoose opposed : Description → Prop)
    (ignorant : ¬ known circumstance)
    (knowledge : ∀ d, actuallyWilled d → known d)
    (unchanged : wouldChoose circumstance)
    (agreement : ∀ d, wouldChoose d → ¬ opposed d) :
    ¬ actuallyWilled circumstance ∧ ¬ opposed circumstance ∧ ¬ (∀ d, ¬ actuallyWilled d → opposed d) := by
  have notWilled : ¬ actuallyWilled circumstance := fun w => ignorant (knowledge circumstance w)
  have no := agreement circumstance unchanged
  exact ⟨notWilled, no, fun all => no (all circumstance notWilled)⟩

/-- I–II.6.8 co. Job 21 supplies the refusal of knowledge. Either of the stated ulterior ends can motivate the choice. -/
theorem affected_ignorance_can_be_sought_for_exculpation_or_to_avoid_restraint {Agent : Type}
    (a : Agent)
    (seeksExcuse avoidsRestraint choosesIgnorance voluntary : Agent → Prop)
    (motive : seeksExcuse a ∨ avoidsRestraint a)
    (pretext : ∀ p, seeksExcuse p → choosesIgnorance p)
    (license : ∀ p, avoidsRestraint p → choosesIgnorance p)
    (elicited : ∀ p, choosesIgnorance p → voluntary p) :
    choosesIgnorance a ∧ voluntary a := by
  have h := motive.elim (pretext a) (license a)
  exact ⟨h, elicited a h⟩

/-- I–II.6.8 s.c. and co. Equal answers to the informed-choice test leave the attribution of ignorance open. Only inculpable causal ignorance excuses without qualification. -/
theorem the_same_counterfactual_refusal_can_accompany_voluntary_or_inculpable_ignorance {Agent : Type}
    (negligent diligent : Agent)
    (wouldProceed voluntaryIgnorance causalIgnorance involuntarySimply involuntaryInARespect : Agent → Prop)
    (contrast : ¬ wouldProceed negligent ∧ ¬ wouldProceed diligent)
    (voluntary : voluntaryIgnorance negligent)
    (innocent : ¬ voluntaryIgnorance diligent)
    (causal : causalIgnorance negligent ∧ causalIgnorance diligent)
    (antecedent : ∀ p, causalIgnorance p → ¬ voluntaryIgnorance p → ¬ wouldProceed p → involuntarySimply p)
    (consequent : ∀ p, causalIgnorance p → voluntaryIgnorance p → ¬ wouldProceed p → involuntaryInARespect p ∧ ¬ involuntarySimply p) :
    (involuntaryInARespect negligent ∧ ¬ involuntarySimply negligent) ∧ involuntarySimply diligent ∧ ¬ (∀ p, ¬ wouldProceed p → involuntarySimply p) := by
  have limited := consequent negligent causal.1 voluntary contrast.1
  have full := antecedent diligent causal.2 innocent contrast.2
  exact ⟨limited, full, fun all => limited.2 (all negligent contrast.1)⟩

/-- Four ways to encounter an unknown circumstance in I–II.6.8. -/
inductive Encounter where
  | acceptsKnowing
  | avoidsKnowledge
  | neglectsInquiry
  | dulyInvestigates
  deriving DecidableEq

def proceeds (caseAtHand : Encounter) (informed : Bool) : Bool :=
  !informed || decide (caseAtHand = .acceptsKnowing)

def answerableForIgnorance (caseAtHand : Encounter) : Prop :=
  caseAtHand = .avoidsKnowledge ∨ caseAtHand = .neglectsInquiry

def involuntaryThroughIgnorance (caseAtHand : Encounter) : Prop :=
  proceeds caseAtHand false ≠ proceeds caseAtHand true ∧ ¬ answerableForIgnorance caseAtHand

/-- I–II.6.8 co. Holding the circumstance fixed and varying information
    distinguishes the two tests. All four cases proceed while uninformed. -/
theorem varying_information_and_attribution_separates_four_cases_of_ignorance (e : Encounter) :
    proceeds e false = true ∧
    (proceeds e true = true ↔ e = .acceptsKnowing) ∧
    (involuntaryThroughIgnorance e ↔ e = .dulyInvestigates) := by
  cases e <;> simp [proceeds, involuntaryThroughIgnorance, answerableForIgnorance]

/-- I–II.6.8 arg. 1. The major premise about pardon and the instance described in First Corinthians disprove a universal claim. -/
theorem universal_pardon_for_ignorance_would_follow_only_from_an_unrestricted_excuse {Act : Type}
    (a : Act)
    (ignorant involuntary meritsPardon : Act → Prop)
    (ignorance : ignorant a)
    (withoutPardon : ¬ meritsPardon a)
    (damascene : ∀ x, involuntary x → meritsPardon x) :
    ¬ (∀ x, ignorant x → involuntary x) := by
  exact fun all => withoutPardon (damascene a (all a ignorance))

end Aquinas.DesireAttentionAndIgnorance
