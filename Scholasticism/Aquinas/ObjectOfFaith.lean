import Scholasticism.Aquinas.SacredDoctrine

universe u v

namespace Aquinas.ObjectOfFaith

/-- II-II.1.1. The material topic of an act of faith can be a creature.
    Its formal ground remains the First Truth in every case. -/
theorem one_ground_many_topics {Claim : Type u} {Ground : Type v}
    (believed aboutGod orderedToGod : Claim → Prop) (ground : Claim → Ground)
    (firstTruth : Ground)
    (authority : ∀ p, believed p → ground p = firstTruth)
    (material : ∀ p, believed p → aboutGod p ∨ orderedToGod p)
    {p q : Claim} (hp : believed p) (hq : believed q) (creature : ¬ aboutGod q) :
    ground p = ground q ∧ orderedToGod q :=
  ⟨(authority p hp).trans (authority q hq).symm, (material q hq).resolve_left creature⟩

/-- II-II.1.2. Predication on the side of the believer and simplicity of
    the thing reached concern different subjects. Both descriptions can hold. -/
theorem enunciation_reaches_a_simple_thing {Claim : Type u} {Thing : Type v}
    (expresses : Claim → Thing → Prop) (complex : Claim → Prop) (simple : Thing → Prop)
    {t : Thing} (object : simple t) (human : ∃ p, expresses p t)
    (judgment : ∀ p x, expresses p x → complex p) :
    ∃ p, complex p ∧ expresses p t ∧ simple t := by
  obtain ⟨p, he⟩ := human
  exact ⟨p, judgment p t he, he, object⟩

/-- II-II.1.3. Veracity applies to the formal ground established in a. 1.
    A false material statement accordingly cannot be an object of faith. -/
theorem faith_excludes_false {Claim : Type u} {Ground : Type v}
    (believed trueOf : Claim → Prop) (ground : Claim → Ground) (firstTruth : Ground)
    (authority : ∀ p, believed p → ground p = firstTruth)
    (veracity : ∀ p, ground p = firstTruth → trueOf p) :
    ∀ p, ¬ trueOf p → ¬ believed p :=
  fun p falsehood faith => falsehood (veracity p (authority p faith))

/-- I.1.8 with II-II.1.1 and 1.3. The First Truth supplies the veracity
    premise for the methodological limit on demonstrations against faith. -/
theorem a_demonstration_cannot_contradict_faith {Claim : Type u} {Ground : Type v}
    (article trueOf demonstrable : Claim → Prop) (contrary : Claim → Claim)
    (ground : Claim → Ground) (firstTruth : Ground)
    (authority : ∀ p, article p → ground p = firstTruth)
    (veracity : ∀ p, ground p = firstTruth → trueOf p)
    (sound : ∀ p, demonstrable p → trueOf p)
    (inconsistent : ∀ p, trueOf p → ¬ trueOf (contrary p)) :
    ∀ p, article p → ¬ demonstrable (contrary p) :=
  (SacredDoctrine.argument_from_articles article trueOf trueOf demonstrable contrary
    (fun p q => trueOf p → trueOf q) (fun p ha => veracity p (authority p ha))
    sound inconsistent (fun _ _ hp h => h hp)).2

/-- II-II.1.4–5. The indices must be kept: the same knower, at the same
    stage, with respect to the same proposition. 'Scientific knowledge'
    here means demonstrative scientia. -/
theorem vision_and_faith_in_one_knower {Knower : Type u} {Claim : Type v}
    (faith opinion sees knows objectCompels : Knower → Claim → Prop)
    (faithByChoice : ∀ k p, faith k p → ¬ objectCompels k p)
    (opinionByChoice : ∀ k p, opinion k p → ¬ objectCompels k p)
    (evidence : ∀ k p, sees k p → objectCompels k p)
    (demonstrates : ∀ k p, knows k p → sees k p) :
    (∀ k p, sees k p → ¬ faith k p ∧ ¬ opinion k p) ∧
    (∀ k p, knows k p → ¬ faith k p) := by
  have exclusion := fun k p h => And.intro
    (fun hf => faithByChoice k p hf (evidence k p h))
    (fun ho => opinionByChoice k p ho (evidence k p h))
  exact ⟨exclusion, fun k p hk => (exclusion k p (demonstrates k p hk)).1⟩

/-- II-II.1.5. A pilgrim may believe what an angel sees. The restriction
    to a single knower in the exclusion is indispensable. -/
theorem what_one_believes_another_sees :
    ∃ (faith sees : Bool → Unit → Prop),
      (∀ k p, faith k p → ¬ sees k p) ∧ faith false () ∧ sees true () := by
  refine ⟨fun k _ => k = false, fun k _ => k = true, ?_, rfl, rfl⟩
  intro k _ hf
  subst k
  exact Bool.noConfusion

inductive PaschalEvent where | passion | death | burial | resurrection
  deriving DecidableEq

/-- II-II.1.6. Classification by the distinct difficulty of belief unites
    passion, death, and burial; resurrection poses a further difficulty. -/
def difficulty : PaschalEvent → Bool
  | .resurrection => true
  | _ => false

theorem distinction_by_difficulty :
    difficulty .passion = difficulty .death ∧ difficulty .death = difficulty .burial ∧
    difficulty .resurrection ≠ difficulty .passion := by decide

/-- II-II.1.7. Later explicitation can identify more items explicitly
    without enlarging the covered substance. The strong historical premise
    is that each later explicit article was included in an earlier one. -/
theorem growth_in_explicitation {Claim : Type u} (early late : Claim → Prop)
    (includes : Claim → Claim → Prop)
    (preserved : ∀ p, early p → late p)
    (prior : ∀ p, late p → ∃ q, early q ∧ includes q p)
    (trans : ∀ a b c, includes a b → includes b c → includes a c)
    (newlyExplicit : ∃ p, late p ∧ ¬ early p) :
    (∀ c, (∃ p, late p ∧ includes p c) ↔ ∃ p, early p ∧ includes p c) ∧
      ¬ (∀ p, late p → early p) := by
  constructor
  · intro c
    constructor
    · rintro ⟨p, hp, hpc⟩
      obtain ⟨q, hq, hqp⟩ := prior p hp
      exact ⟨q, hq, trans q p c hqp hpc⟩
    · rintro ⟨p, hp, hpc⟩
      exact ⟨p, preserved p hp, hpc⟩
  · obtain ⟨p, hp, absent⟩ := newlyExplicit
    exact fun same => absent (same p hp)

inductive CreedTopic where
  | unity | father | son | spirit | creation | sanctification | resurrectionOfFlesh | eternalLife
  | conception | nativity | passion | descent | resurrectionOfChrist | ascension | judgment
  deriving DecidableEq, BEq

open CreedTopic in
def elements : List CreedTopic :=
  [unity, father, son, spirit, creation, sanctification, resurrectionOfFlesh, eternalLife,
    conception, nativity, passion, descent, resurrectionOfChrist, ascension, judgment]

def dividedIntoFourteen : CreedTopic → CreedTopic
  | .eternalLife => .resurrectionOfFlesh
  | topic => topic

def dividedIntoTwelve : CreedTopic → CreedTopic
  | .son | .spirit => .father
  | .nativity => .conception
  | topic => topic

/-- II-II.1.8. Two enumerations regroup the very same subjects. Representatives
    in these functions are labels for headings, not identifications of persons or events. -/
theorem two_enumerations_of_the_creed :
    (elements.map dividedIntoFourteen).eraseDups.length = 14 ∧
    (elements.map dividedIntoTwelve).eraseDups.length = 12 := by decide

/-- II-II.1.9. A compilation makes all the collected articles available
    to each recipient. The conclusion concerns successful proposal to hearers. -/
theorem a_creed_for_many_hearers {Hearer : Type u} {Claim : Type v}
    (receivesCreed : Hearer → Prop) (article included : Claim → Prop)
    (offered : Hearer → Claim → Prop)
    (collection : ∀ p, article p → included p)
    (distribution : ∀ h p, receivesCreed h → included p → offered h p) :
    ∀ h, receivesCreed h → ∀ p, article p → offered h p :=
  fun h received p ha => distribution h p received (collection p ha)

/-- II-II.1.10. The premise about final judgment is ecclesiological.
    Reserving a formula that binds the whole Church to that jurisdiction
    singles out the authority authorized to publish a new creed. -/
theorem authority_to_issue_a_creed {Office : Type u} (pontiff : Office)
    (issue finalJudgment : Office → Prop)
    (reserve : ∀ o, issue o → finalJudgment o)
    (wholeChurch : ∀ o, finalJudgment o → o = pontiff)
    (competence : finalJudgment pontiff)
    (express : ∀ o, finalJudgment o → issue o) :
    ∀ o, issue o ↔ o = pontiff := by
  intro o
  constructor
  · exact fun h => wholeChurch o (reserve o h)
  · intro h
    exact h ▸ express pontiff competence

end Aquinas.ObjectOfFaith
