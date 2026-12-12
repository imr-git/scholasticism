import Scholasticism.Lombard.CreativeGoodness
namespace Lombard

/-- III.1.1–2, pl-l3d1c1-d1e154. If both births belong to one bearer of filiation, the eternal Son is the fitting subject. -/
theorem fittingness_of_preserving_one_filial_subject {Person : Type}
    (son father : Person)
    (eternallyFilial fitting canAssume : Person → Prop)
    (onlySon : ∀ p, eternallyFilial p → p = son)
    (sameBearer : ∀ p, fitting p → eternallyFilial p)
    (distinction : father ≠ son)
    (capacity : canAssume father) :
    (∀ p, fitting p → p = son) ∧ canAssume father ∧ ¬ fitting father := by
  have unique := fun p h => onlySon p (sameBearer p h)
  exact ⟨unique, capacity, fun h => distinction (unique father h)⟩

/-- III.2.1–2, pl-l3d2c2-d1e117. The healing principle applies to each constituent of humanity. -/
theorem whole_human_healing_requires_flesh_and_soul {Constituent : Type}
    (flesh soul : Constituent)
    (humanPart healed assumed : Constituent → Prop)
    (body : humanPart flesh)
    (mind : humanPart soul)
    (whole : ∀ c, humanPart c → healed c)
    (remedy : ∀ c, healed c → assumed c) :
    assumed flesh ∧ assumed soul := by
  exact ⟨remedy flesh (whole flesh body), remedy soul (whole soul mind)⟩

/-- III.2.3, pl-l3d2c3-d1e117. At every stage where the flesh is already conceived its personal union has begun. -/
theorem conception_leaves_no_unassumed_flesh_interval {Time : Type}
    (conceived united : Time → Prop)
    (conception union : Time)
    (atOrAfter : Time → Time → Prop)
    (conceptionTime : ∀ t, conceived t → atOrAfter t conception)
    (sameBeginning : conception = union)
    (assumption : ∀ t, atOrAfter t union → united t) :
    ¬ (∃ t, conceived t ∧ ¬ united t) := by
  rintro ⟨t, present, separate⟩
  exact separate (assumption t (sameBeginning ▸ conceptionTime t present))

/-- III.3.1–4, pl-l3d3c3-d1e120. Hebrews 7 is read as distinguishing material lineage and the ordinary mode of descent. -/
theorem material_descent_does_not_make_christ_tithed_in_abraham {Person : Type}
    (christ : Person)
    (lineage seminallyIncluded tithed : Person → Prop)
    (flesh : lineage christ)
    (exception : ¬ seminallyIncluded christ)
    (levitical : ∀ p, tithed p → seminallyIncluded p) :
    lineage christ ∧ ¬ tithed christ := by
  exact ⟨flesh, fun h => exception (levitical christ h)⟩

/-- III.4.1–3, pl-l3d4c2-d1e121. Agent of the work and personal father are distinct relations. -/
theorem efficient_agency_in_conception_does_not_make_a_father {Person : Type}
    (spirit father : Person)
    (actsInConception fatherOfSon : Person → Prop)
    (agency : actsInConception spirit)
    (onlyFather : ∀ p, fatherOfSon p → p = father)
    (distinct : spirit ≠ father) :
    actsInConception spirit ∧ ¬ (∀ p, actsInConception p → fatherOfSon p) := by
  exact ⟨agency, fun transfer => distinct (onlyFather spirit (transfer spirit agency))⟩

/-- III.5.1–3, pl-l3d5c3-d1e115. Soul and flesh do not first constitute a distinct personal subject apart from the Word. -/
theorem assumption_excludes_an_antecedent_independent_person {Person : Type}
    (assumedAsPrior subsistedApartBefore : Person → Prop)
    (humanityAssumed : Prop)
    (natureTaken : humanityAssumed)
    (personReading : ∀ p, assumedAsPrior p → subsistedApartBefore p)
    (simultaneous : ∀ p, ¬ subsistedApartBefore p) :
    humanityAssumed ∧ ¬ (∃ p, assumedAsPrior p) := by
  exact ⟨natureTaken, fun ⟨p, h⟩ => simultaneous p (personReading p h)⟩

/-- III.6.2–6, pl-l3d6c3-d1e117 and pl-l3d6c4-d1e117. Compare the second and third reported theories as theories rather than simultaneous assertions about Christ. -/
theorem one_person_does_not_adjudicate_the_three_accounts {Account : Type}
    (compositeView clothingView : Account)
    (onePerson compositePerson : Account → Prop)
    (commonSecond : onePerson compositeView)
    (commonThird : onePerson clothingView)
    (second : compositePerson compositeView)
    (third : ¬ compositePerson clothingView) :
    ¬ (∀ a, onePerson a → compositePerson a) ∧ ¬ (∀ a, onePerson a → ¬ compositePerson a) := by
  exact ⟨fun rule => third (rule clothingView commonThird), fun rule => rule compositeView commonSecond second⟩

/-- III.7.1–3, pl-l3d7c2-d1e114. The human respect of predestination differs from acquiring the eternal filiation. -/
theorem appointment_as_man_does_not_begin_divine_sonship {Time : Type}
    (isSon : Time → Prop)
    (beginsSonship predestinedAsHuman : Prop)
    (eternal : ∀ t, isSon t)
    (newStatus : beginsSonship → ∃ t, ¬ isSon t)
    (humanity : predestinedAsHuman) :
    predestinedAsHuman ∧ ¬ beginsSonship := by
  refine ⟨humanity, ?_⟩
  intro h
  obtain ⟨t, absent⟩ := newStatus h
  exact absent (eternal t)

/-- III.8.1–2, pl-l3d8c1-d1e120. Distinct sources distinguish births; their bearer is the same. -/
theorem two_nativities_have_one_personal_subject {Birth Person : Type}
    (eternal temporal : Birth)
    (father virgin son : Person)
    (source bearer : Birth → Person)
    (divineBirth : source eternal = father)
    (humanBirth : source temporal = virgin)
    (different : father ≠ virgin)
    (first : bearer eternal = son)
    (second : bearer temporal = son) :
    eternal ≠ temporal ∧ bearer eternal = bearer temporal := by
  refine ⟨?_, first.trans second.symm⟩
  intro same
  exact different (divineBirth.symm.trans ((congrArg source same).trans humanBirth))

/-- III.9, pl-l3d9c1-d1e123. The second reported reading distinguishes the mode of approach from the recipient. -/
theorem worship_of_the_incarnate_word_has_a_divine_recipient {Person Act : Type}
    (word : Person)
    (worship : Act)
    (recipient : Act → Person)
    (creator solelyCreated : Person → Prop)
    (directed : recipient worship = word)
    (deity : creator word)
    (distinction : ∀ p, creator p → ¬ solelyCreated p) :
    creator (recipient worship) ∧ ¬ solelyCreated (recipient worship) := by
  rw [directed]
  exact ⟨deity, distinction word deity⟩

/-- III.10.1–3, pl-l3d10c3-d1e117. The union is granted by grace to a person who is already Son by nature. -/
theorem grace_of_union_does_not_make_the_son_adoptive {Person : Type}
    (word : Person)
    (naturalSon adopted gracedUnion : Person → Prop)
    (eternal : naturalSon word)
    (union : gracedUnion word)
    (adoption : ∀ p, adopted p → ¬ naturalSon p) :
    gracedUnion word ∧ ¬ adopted word := by
  exact ⟨union, fun h => adoption word h eternal⟩

end Lombard
