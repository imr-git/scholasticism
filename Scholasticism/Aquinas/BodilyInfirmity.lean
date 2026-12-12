import Scholasticism.Aquinas.MoralWounds

namespace Aquinas.BodilyInfirmity

/-- III.14.1. The same accepted condition contributes differently to three ends:
    a penalty borne for another, credible evidence of humanity, and an example
    of endurance. The argument is for fittingness relative to those ends. -/
theorem bodily_weakness_serves_three_ends {Condition : Type}
    (weakness : Condition) (penal visible borneFreely endured : Condition → Prop)
    (matter evidence exemplifies : Condition → Prop)
    (penalty : penal weakness) (seen : visible weakness)
    (accepted : borneFreely weakness) (patience : endured weakness)
    (satisfy : ∀ c, penal c → borneFreely c → matter c)
    (witness : ∀ c, visible c → evidence c)
    (imitate : ∀ c, endured c → borneFreely c → exemplifies c) :
    matter weakness ∧ evidence weakness ∧ exemplifies weakness :=
  ⟨satisfy weakness penalty accepted, witness weakness seen, imitate weakness patience accepted⟩

/-- III.14.1 ad 1. Charity supplies the principle and suffering the material
    of satisfaction. Perfection in one respect does not remove the other. -/
theorem satisfaction_needs_an_inward_principle_and_something_borne
    {Person Event : Type} (christ : Person) (charity : Person → Prop)
    (bears effective : Person → Event → Prop) (penalty : Event → Prop)
    (love : charity christ) (material : ∃ e, bears christ e ∧ penalty e)
    (efficacy : ∀ p e, charity p → bears p e → penalty e → effective p e) :
    ∃ e, penalty e ∧ effective christ e := by
  obtain ⟨e, borne, debt⟩ := material
  exact ⟨e, debt, efficacy christ e love borne debt⟩

/-- III.14.1 ad 2. Ordinary transmission of glory to the body is qualified
    by a divine dispensation. The model keeps both the ordinary rule and
    a subject whose soul enjoys beatitude while its body remains passible. -/
theorem a_dispensation_can_suspend_the_bodily_effect_of_glory :
    ∃ (vision ordinary bodilyGlory : Bool → Prop),
      (∀ p, vision p → ordinary p → bodilyGlory p) ∧
      (∃ p, vision p ∧ ordinary p ∧ bodilyGlory p) ∧ (∃ p, vision p ∧ ¬ bodilyGlory p) :=
  ⟨fun _ => True, fun p => p = true, fun p => p = true,
    fun _ _ h => h, ⟨true,True.intro,rfl,rfl⟩, ⟨false,True.intro,Bool.noConfusion⟩⟩

/-- III.14.1 ad 3. A penalty can be borne for a fault attributable to
    someone other than its bearer. Romans 5 and Isaiah 53 supply different premises. -/
theorem bearing_anothers_penalty_does_not_transfer_the_fault {Person : Type}
    (christ debtor : Person) (atFault : Person → Prop) (bearsFor : Person → Person → Prop)
    (sinless : ¬ atFault christ) (debt : atFault debtor) (accepts : bearsFor christ debtor) :
    christ ≠ debtor ∧ (∃ p, atFault p ∧ bearsFor christ p) ∧ ¬ atFault christ :=
  ⟨fun same => sinless (same ▸ debt), ⟨debtor,debt,accepts⟩, sinless⟩

/-- III.14.1 ad 4. One sign can disclose the humanity while concealing the
    divinity from an observer, even when recognizing the humanity is a means
    to subsequently knowing the divinity. The modalities and times differ. -/
theorem humanity_can_be_manifest_before_divinity_is_recognized :
    ∃ (recognizesHuman recognizesDivine : Bool → Prop), recognizesHuman false ∧
      ¬ recognizesDivine false ∧ recognizesDivine true ∧ (∀ t, recognizesDivine t → recognizesHuman t) :=
  ⟨fun _ => True, fun t => t = true,True.intro,Bool.noConfusion,rfl,fun _ _ => True.intro⟩

/-- III.14.2. At any stage where the material condition is operative, its
    consequence follows. A voluntary assumption makes that condition actual.
    Natural aversion and deliberate consent can concern the same event. -/
theorem material_necessity_is_compatible_with_deliberate_acceptance
    {World Event : Type} (here : World) (death : Event) (assumes ordinary : World → Prop)
    (follows : World → Event → Prop) (consents recoils : Event → Prop)
    (choice : assumes here) (permits : ∀ w, assumes w → ordinary w)
    (necessity : ∀ w, ordinary w → follows w death)
    (rational : consents death) (natural : recoils death) :
    follows here death ∧ consents death ∧ recoils death ∧ (∀ w, assumes w → follows w death) :=
  ⟨necessity here (permits here choice), rational, natural, fun w h => necessity w (permits w h)⟩

/-- III.14.2 ad 3. A superior subject need not be the stronger cause of
    every particular effect. Comparing one local effect reverses the ranking. -/
theorem preeminence_does_not_order_every_particular_effect :
    ∃ (rank efficacy : Bool → Nat), rank false < rank true ∧ efficacy true < efficacy false :=
  ⟨fun soul => if soul then 1 else 0, fun soul => if soul then 0 else 1, by decide, by decide⟩

/-- III.14.3. To contract a bodily liability in the strict sense is to
    incur it as a debt of sin. Real possession together with sinlessness
    therefore separates the class of bearers from that of contractors. -/
theorem voluntarily_borne_weakness_need_not_be_contracted {Person : Type}
    (christ : Person) (exposed contracted indebted : Person → Prop)
    (accepted : exposed christ) (innocence : ¬ indebted christ)
    (origin : ∀ p, contracted p → indebted p) :
    exposed christ ∧ ¬ contracted christ ∧ ¬ (∀ p, exposed p → contracted p) :=
  ⟨accepted, fun h => innocence (origin christ h), fun all => innocence (origin christ (all christ accepted))⟩

/-- III.14.3 ad 2–3. Apply the account of lost protection at I–II.85.5
    to the debtor. Both subjects are exposed, though the other's voluntary
    assumption does not have the same proximate cause. -/
theorem the_same_bodily_condition_can_have_two_origins {P : Type}
    (debtor christ : P) (loss unprotected corruptible exposed : P → Prop)
    (fallen : loss debtor) (material : corruptible debtor)
    (gift : ∀ p, loss p → unprotected p) (effect : ∀ p, corruptible p → unprotected p → exposed p)
    (assumed : exposed christ) (sinless : ¬ loss christ) :
    exposed debtor ∧ exposed christ ∧ ¬ (∀ p, exposed p → loss p) :=
  ⟨Aquinas.MoralWounds.loss_of_a_preserving_gift_can_account_for_mortality
      loss unprotected corruptible exposed debtor fallen material gift effect,
    assumed,fun universal => sinless (universal christ assumed)⟩

/-- III.14.4. Meeting both criteria distinguishes common blameless
    afflictions from imperfections of the mind and particular bodily defects. -/
theorem common_afflictions_preserving_perfection_are_selected {D : Type}
    (common impairs assumed : D → Prop) (mortality ignorance particular : D)
    (selection : ∀ d, assumed d ↔ common d ∧ ¬ impairs d)
    (universal : common mortality) (innocuous : ¬ impairs mortality)
    (contrary : impairs ignorance) (contingent : ¬ common particular) :
    assumed mortality ∧ ¬ assumed ignorance ∧ ¬ assumed particular :=
  ⟨(selection mortality).2 ⟨universal,innocuous⟩,fun h => ((selection ignorance).1 h).2 contrary,
    fun h => contingent ((selection particular).1 h).1⟩

/-- III.14.4 ad 1. Removal of a shared necessary root prevents each
    particular disorder that requires the root, independently of which
    additional particular cause might have been present. -/
theorem restoring_a_common_root_reaches_particular_defects {D Stage : Type}
    (after : Stage) (susceptible : Stage → Prop) (afflicted : Stage → D → Prop)
    (requiresRoot : ∀ s d, afflicted s d → susceptible s) (restored : ¬ susceptible after) :
    ∀ d, ¬ afflicted after d := fun d h => restored (requiresRoot after d h)

/-- III.14.4 s.c. Two mutually exclusive conditions cannot both be borne
    in the same respect at the same time. -/
theorem incompatible_conditions_rule_out_universal_assumption {D : Type}
    (bears : D → Prop) (a b : D) (opposed : bears a → ¬ bears b) :
    ¬ (∀ d, bears d) := fun all => opposed (all a) (all b)

/-- III.14.4 ad 3. A less grave defect may be particular while the
    graver one is common. Downward closure under severity would be a further rule. -/
theorem assuming_the_graver_common_defect_can_leave_a_lesser_one :
    ∃ (common assumed : Bool → Prop) (gravity : Bool → Nat),
      (∀ d, assumed d ↔ common d) ∧ gravity false < gravity true ∧ assumed true ∧ ¬ assumed false :=
  ⟨fun d => d = true,fun d => d = true,fun d => if d then 1 else 0,
    fun _ => Iff.rfl, by decide, rfl,Bool.noConfusion⟩

/-- III.14.1 s.c. Hebrews 2 supplies an enabling relation between having
    suffered and being able to assist others who undergo trial. Fittingness
    further requires the premise that this assistance belongs to the end. -/
theorem being_able_to_help_is_a_reason_of_fittingness {C : Type}
    (chosen : C) (permitsSuffering enablesHelp fitting : C → Prop) (commission : Prop)
    (human : permitsSuffering chosen) (endOfMission : commission)
    (hebrews : ∀ c, permitsSuffering c → enablesHelp c)
    (endReason : ∀ c, commission → enablesHelp c → fitting c) : fitting chosen :=
  endReason chosen endOfMission (hebrews chosen human)

/-- III.14.3 ad 1. Even with a common nature and a shared liability,
    the causal manner in which mother and child possess the liability
    need not coincide. -/
theorem common_lineage_does_not_transfer_the_mode_of_incurring_a_debt :
    ∃ (fromMother : Bool → Bool → Prop) (vulnerable contracted : Bool → Prop),
      fromMother true false ∧ vulnerable false ∧ vulnerable true ∧ contracted false ∧ ¬ contracted true :=
  ⟨fun child mother => child = true ∧ mother = false,fun _ => True,fun p => p = false,
    ⟨rfl,rfl⟩,True.intro,True.intro,rfl,Bool.noConfusion⟩

end Aquinas.BodilyInfirmity
