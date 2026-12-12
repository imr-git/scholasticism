import Scholasticism.Aquinas.TertiaSacramentalSigns

namespace Aquinas.Tertia

/-- ST III.64.1. Minister, sign and principal agent. -/
theorem different_external_ministers_can_belong_to_one_principal_interior_agency
    (E F : Type)
    (minister rite : E)
    (god : F)
    (actsThrough : F → E → Prop)
    (instrumentOf : E → F → Prop)
    (person : actsThrough god minister)
    (sign : actsThrough god rite)
    (agency : ∀ x y, actsThrough x y → instrumentOf y x)
    : instrumentOf minister god ∧ instrumentOf rite god := ⟨agency god minister person, agency god rite sign⟩

/-- ST III.64.2. The power of instituting sacraments. -/
theorem the_institutor_of_an_efficacious_sign_must_supply_its_instrumental_power
    (E : Type)
    (god alleged : E)
    (institutesSacrament sourceOfItsPower : E → Prop)
    (institution : institutesSacrament alleged)
    (causation : ∀ x, institutesSacrament x → sourceOfItsPower x)
    (divineOnly : ∀ x, sourceOfItsPower x → x = god)
    : alleged = god := divineOnly alleged (causation alleged institution)

/-- ST III.64.3. Christ’s authority and power of excellence. -/
theorem the_same_person_has_principal_authority_and_instrumental_efficacy_in_different_respects
    (E F : Type)
    (christ : E)
    (humanity divinity : F)
    (principallyActs instrumentallyActs : E → F → Prop)
    (godhead : principallyActs christ divinity)
    (assumption : instrumentallyActs christ humanity)
    : ∃ x, principallyActs x divinity ∧ instrumentallyActs x humanity := ⟨christ, godhead, assumption⟩

/-- ST III.64.4. What could be communicated to ministers. -/
theorem uncommunicable_authority_is_distinct_from_a_communicable_power_of_excellence
    (E : Type)
    (authority excellence : E)
    (couldBeCommunicated : E → Prop)
    (divineOnly : ¬ couldBeCommunicated authority)
    (instrument : couldBeCommunicated excellence)
    : authority ≠ excellence := fun h => divineOnly (h ▸ instrument)

/-- ST III.64.5. The character of the minister and the effective rite. -/
theorem instrumental_efficacy_does_not_require_the_ministers_personal_goodness
    (E : Type)
    (minister : E)
    (executesRite goodness valid : E → Prop)
    (act : executesRite minister)
    (deficient : ¬ goodness minister)
    (principalCause : ∀ x, executesRite x → valid x)
    : valid minister ∧ ¬ goodness minister := ⟨principalCause minister act, deficient⟩

/-- ST III.64.6. Fault in unworthy administration. -/
theorem a_valid_ministerial_act_can_still_be_gravely_unfitting_for_the_agent
    (E : Type)
    (minister : E)
    (actsUnworthily validMinistry profanesSacred : E → Prop)
    (act : actsUnworthily minister)
    (efficacy : validMinistry minister)
    (disorder : ∀ x, actsUnworthily x → profanesSacred x)
    : validMinistry minister ∧ profanesSacred minister := ⟨efficacy, disorder minister act⟩

/-- ST III.64.7. An extraordinary minister. -/
theorem extraordinary_angelic_ministry_does_not_redefine_the_ordinary_human_office
    (E : Type)
    (angel : E)
    (exceptionallyCommissioned ordinarilyAuthorized : E → Prop)
    (exceptionCase : exceptionallyCommissioned angel)
    (ordinaryOrder : ¬ ordinarilyAuthorized angel)
    : ¬ (∀ x, exceptionallyCommissioned x → ordinarilyAuthorized x) := fun h => ordinaryOrder (h angel exceptionCase)

/-- ST III.64.8. Intention and underdetermination by the outward act. -/
theorem an_outward_washing_with_several_uses_requires_determination_to_this_rite
    (E : Type)
    (washing : E)
    (intendsChurchAct otherPurposeOnly baptismalAct : E → Prop)
    (ordinaryUse : otherPurposeOnly washing)
    (exclusion : ∀ x, otherPurposeOnly x → ¬ intendsChurchAct x)
    (requirement : ∀ x, baptismalAct x → intendsChurchAct x)
    : ¬ baptismalAct washing := fun h => exclusion washing ordinaryUse (requirement washing h)

/-- ST III.64.9. The minister’s belief and intention. -/
theorem personal_unbelief_need_not_remove_the_intention_required_of_a_minister
    (E : Type)
    (minister : E)
    (personallyBelieves intendsChurchAct otherConditions valid : E → Prop)
    (unbelief : ¬ personallyBelieves minister)
    (intention : intendsChurchAct minister)
    (rite : otherConditions minister)
    (criterion : ∀ x, intendsChurchAct x → otherConditions x → valid x)
    : valid minister ∧ ¬ personallyBelieves minister := ⟨criterion minister intention rite, unbelief⟩

/-- ST III.64.10. The intention of the rite and an ulterior end. -/
theorem an_evil_further_purpose_can_follow_a_valid_sacramental_intention
    (E : Type)
    (minister : E)
    (intendsChurchRite furtherEvilPurpose valid culpable : E → Prop)
    (near : intendsChurchRite minister)
    (remote : furtherEvilPurpose minister)
    (goodForm : ∀ x, intendsChurchRite x → valid x)
    (moralAssessment : ∀ x, furtherEvilPurpose x → culpable x)
    : valid minister ∧ culpable minister := ⟨goodForm minister near, moralAssessment minister remote⟩

/-- The offices in Aquinas’s analogy of the spiritual and bodily life (III.65.1). -/
inductive SacramentalOffice where
  | baptismOffice
  | confirmationOffice
  | eucharistOffice
  | penanceOffice
  | anointingOffice
  | orderOffice
  | marriageOffice

open SacramentalOffice

/-- ST III.65.1. The seven offices of spiritual life. -/
theorem the_five_personal_and_two_communal_offices_exhaust_the_given_classification
    (office : SacramentalOffice)
    (personal communal : SacramentalOffice → Prop)
    (birth : personal baptismOffice)
    (growth : personal confirmationOffice)
    (nourishment : personal eucharistOffice)
    (healing : personal penanceOffice)
    (convalescence : personal anointingOffice)
    (government : communal orderOffice)
    (propagation : communal marriageOffice)
    : personal office ∨ communal office := by
  cases office <;> first | apply Or.inl; assumption | apply Or.inr; assumption

/-- ST III.65.2. The order of the sacraments. -/
theorem generation_precedes_growth_and_growth_precedes_the_perfection_of_an_end
    (E : Type)
    (baptism confirmation eucharist : E)
    (beforeByNature : E → E → Prop)
    (entry : beforeByNature baptism confirmation)
    (progress : beforeByNature confirmation eucharist)
    (ordering : ∀ x y z, beforeByNature x y → beforeByNature y z → beforeByNature x z)
    : beforeByNature baptism eucharist := ordering baptism confirmation eucharist entry progress

/-- ST III.65.3. Primacy of the Eucharist. -/
theorem the_highest_sacrament_as_end_need_not_be_the_first_in_reception
    (E : Type)
    (baptism eucharist : E)
    (orderedTo receivedBefore : E → E → Prop)
    (endRule : orderedTo baptism eucharist)
    (entrance : receivedBefore baptism eucharist)
    (order : ∀ x y, receivedBefore x y → ¬ receivedBefore y x)
    : orderedTo baptism eucharist ∧ ¬ receivedBefore eucharist baptism := ⟨endRule, order baptism eucharist entrance⟩

/-- ST III.65.4. Senses of necessity. -/
theorem necessity_for_a_community_is_distinct_from_necessity_for_each_member
    (E : Type)
    (community individual : E)
    (sustainsPropagation individuallyNecessary : E → Prop)
    (common : sustainsPropagation community)
    (person : ¬ individuallyNecessary individual)
    : (∃ x, sustainsPropagation x) ∧ ¬ (∀ x, individuallyNecessary x) := ⟨⟨community, common⟩, fun h => person (h individual)⟩

end Aquinas.Tertia
