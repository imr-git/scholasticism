import Scholasticism.Lombard.Generation
namespace Lombard

/-- I.11.1–2. Lombard argues from the two genitives by taking personal possession here to signify origin. -/
theorem spirit_of_two_distinct_persons {Person : Type}
    (father son spirit : Person)
    (spiritOf proceedsFrom : Person → Person → Prop)
    (fatherTitle : spiritOf spirit father)
    (sonTitle : spiritOf spirit son)
    (originReading : ∀ p q, spiritOf p q → proceedsFrom p q)
    (personal : father ≠ son) :
    ∃ x y, x ≠ y ∧ proceedsFrom spirit x ∧ proceedsFrom spirit y := by
  exact ⟨father, son, personal, originReading spirit father fatherTitle, originReading spirit son sonTitle⟩

/-- I.12.1. The eternal communication to the Son excludes the temporal alternative in the objection. -/
theorem no_interval_between_spirations {Time : Type}
    (born fatherSpirates sonSpirates : Time → Prop)
    (coeternal : ∀ t, born t)
    (communicated : ∀ t, born t → fatherSpirates t → sonSpirates t) :
    ¬ ∃ t, fatherSpirates t ∧ ¬ sonSpirates t := by
  rintro ⟨t, fromFather, absent⟩
  exact absent (communicated t (coeternal t) fromFather)

/-- I.12.2. Whatever perfection belongs to the whole Spirit is present under either description of origin. -/
theorem one_entire_terminus_of_procession {Spirit Perfection : Type}
    (fromFather fromSon whole : Spirit)
    (possesses : Spirit → Perfection → Prop)
    (first : fromFather = whole)
    (second : fromSon = whole) :
    ∀ a, possesses fromFather a ↔ possesses fromSon a := by
  intro a
  rw [first, second]

/-- I.13.1–4. Only-begotten status excludes generation of the Spirit. Positive origin excludes the strong sense of unbegotten. -/
theorem unbegotten_has_two_readings {Person : Type}
    (father son spirit : Person)
    (begotten : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (onlySon : ∀ p, begotten p → p = son)
    (distinct : spirit ≠ son)
    (procession : fromPerson spirit father) :
    ¬ begotten spirit ∧ ¬ (∀ p, ¬ fromPerson spirit p) := by
  exact ⟨fun h => distinct (onlySon spirit h), fun h => h father procession⟩

/-- I.14.2–3. Distinguish receiving the Spirit from imparting him by the minister’s own authority. -/
theorem minister_petitions_for_the_personal_gift {Agent : Type}
    (minister recipient : Agent)
    (receivesSpirit divine : Agent → Prop)
    (petitions bestows : Agent → Agent → Prop)
    (prayer : petitions minister recipient)
    (gift : receivesSpirit recipient)
    (authority : ∀ p q, bestows p q → divine p)
    (humanMinister : ¬ divine minister) :
    ∃ p, petitions minister p ∧ receivesSpirit p ∧ ¬ bestows minister p := by
  exact ⟨recipient, prayer, gift, fun h => humanMinister (authority minister recipient h)⟩

/-- I.15.1–5, 9–10. The external act can be the Son’s own while paternity remains a relation to another. -/
theorem son_cooperates_in_his_own_mission {Person Work : Type}
    (son : Person)
    (mission : Work)
    (divine : Person → Prop)
    (externalWork : Work → Prop)
    (acts : Person → Work → Prop)
    (begets : Person → Person → Prop)
    (deity : divine son)
    (manifestation : externalWork mission)
    (common : ∀ p w, divine p → externalWork w → acts p w)
    (origin : ∀ p, ¬ begets p p) :
    acts son mission ∧ ¬ begets son son := by
  exact ⟨common son mission deity manifestation, origin son⟩

/-- I.15.6–8. Inward discovery by another mind makes a later mission without another incarnation. -/
theorem repeated_mission_and_unique_incarnation {Time : Type}
    (nativity later : Time)
    (incarnate knownInwardly sent : Time → Prop)
    (uniqueBirth : ∀ t, incarnate t → t = nativity)
    (laterTime : later ≠ nativity)
    (discovery : knownInwardly later)
    (interior : ∀ t, knownInwardly t → sent t) :
    ∃ t, sent t ∧ ¬ incarnate t := by
  exact ⟨later, interior later discovery, fun h => laterTime (uniqueBirth later h)⟩

/-- I.16.1. In contrast with the abiding humanity, the dove was not joined forever in personal union. -/
theorem visible_spirit_sign_need_not_be_assumed {Form : Type}
    (dove humanity : Form)
    (appears assumed permanent : Form → Prop)
    (visibleSign : appears dove)
    (passes : ¬ permanent dove)
    (union : ∀ f, assumed f → permanent f)
    (incarnation : assumed humanity) :
    (∃ f, appears f ∧ ¬ assumed f) ∧ permanent humanity := by
  exact ⟨⟨dove, visibleSign, fun h => passes (union dove h)⟩, union humanity incarnation⟩

/-- I.16.2. The comparison of the Son with himself is indexed by natures and cannot collapse the two respects. -/
theorem comparison_in_two_natures {Nature : Type}
    (humanity deity : Nature)
    (less : Nature → Nature → Prop)
    (createdMeasure : less humanity deity)
    (strict : ∀ n, ¬ less n n) :
    humanity ≠ deity ∧ ¬ less deity deity := by
  refine ⟨?_, strict deity⟩
  intro same
  exact strict deity (same ▸ createdMeasure)

/-- I.17.4–6. Distinct measures of reception can attach to one personally identical gift. -/
theorem same_charity_unequally_received {Recipient Gift Measure : Type}
    (first second : Recipient)
    (spirit : Gift)
    (gift : Recipient → Gift)
    (measure : Recipient → Measure)
    (oneGift : ∀ p, gift p = spirit)
    (participation : measure first ≠ measure second) :
    gift first = gift second ∧ ¬ (∀ x y, gift x = gift y → measure x = measure y) := by
  have common := (oneGift first).trans (oneGift second).symm
  exact ⟨common, fun preservation => participation (preservation first second common)⟩

/-- I.18.1–4. Aptness to be given is eternal, while an actual recipient is required for a temporal giving. -/
theorem gift_can_precede_any_recipient {Time Recipient : Type}
    (early : Time)
    (gift : Time → Prop)
    (given existsAt : Time → Recipient → Prop)
    (eternal : ∀ t, gift t)
    (noRecipient : ∀ p, ¬ existsAt early p)
    (actualGiving : ∀ t p, given t p → existsAt t p) :
    ∃ t, gift t ∧ (∀ p, ¬ given t p) := by
  exact ⟨early, eternal early, fun p h => noRecipient p (actualGiving early p h)⟩

/-- I.18.5–6. The Son can be our bread or redeemer though sonship relates to his begetter. -/
theorem beneficiary_is_not_the_begetter {Person : Type}
    (father recipient son : Person)
    (givenTo sonOf : Person → Person → Prop)
    (bestowed : givenTo son recipient)
    (distinct : recipient ≠ father)
    (onlyFather : ∀ p, sonOf son p → p = father) :
    givenTo son recipient ∧ ¬ sonOf son recipient := by
  exact ⟨bestowed, fun h => distinct (onlyFather recipient h)⟩

end Lombard
