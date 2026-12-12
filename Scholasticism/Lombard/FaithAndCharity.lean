import Scholasticism.Lombard.PassionAndRedemption
namespace Lombard

/-- III.21.1–2, pl-l3d21c1-d1e117. The constituents’ union with the Word does not entail their continued union to one another. -/
theorem separation_at_death_does_not_break_personal_union {Constituent : Type}
    (soul body : Constituent)
    (unitedToWord : Constituent → Prop)
    (joined : Constituent → Constituent → Prop)
    (abidingSoul : unitedToWord soul)
    (abidingFlesh : unitedToWord body)
    (death : ¬ joined soul body) :
    ¬ (∀ x y, unitedToWord x → unitedToWord y → joined x y) := by
  exact fun all => death (all soul body abidingSoul abidingFlesh)

/-- III.22.1–4, pl-l3d22c3-d1e115. Lombard distinguishes the hypostasis signified by totus from the nature signified by totum. -/
theorem whole_person_present_without_every_human_constituent {Place : Type}
    (whereBodyIsAbsent : Place)
    (wholePerson bodyPresent : Place → Prop)
    (personEverywhere : ∀ p, wholePerson p)
    (bodyLimited : ¬ bodyPresent whereBodyIsAbsent) :
    ¬ (∀ p, wholePerson p → bodyPresent p) := by
  exact fun distributes => bodyLimited (distributes whereBodyIsAbsent (personEverywhere whereBodyIsAbsent))

/-- III.23.1–5, pl-l3d23c4-d1e115. The example of the demons distinguishes assent from loving adherence. -/
theorem unformed_assent_can_lack_faith_working_by_love {Believer : Type}
    (subject : Believer)
    (assents loves formedFaith : Believer → Prop)
    (belief : assents subject)
    (noCharity : ¬ loves subject)
    (form : ∀ p, formedFaith p → loves p) :
    ∃ p, assents p ∧ ¬ formedFaith p := by
  exact ⟨subject, belief, fun h => noCharity (form subject h)⟩

/-- III.23.3, 6–9. The unity of the thing believed does not identify those who assent to it. -/
theorem one_object_of_faith_can_have_distinct_believers {Believer Content : Type}
    (first second : Believer)
    (creed : Content)
    (believes : Believer → Content → Prop)
    (distinct : first ≠ second)
    (firstFaith : believes first creed)
    (secondFaith : believes second creed) :
    ¬ (∀ x y c, believes x c → believes y c → x = y) := by
  exact fun collapse => distinct (collapse first second creed firstFaith secondFaith)

/-- III.24.1–3, pl-l3d24c2-d1e115. Distinguish contents while retaining the same concrete passion. -/
theorem peter_sees_death_and_believes_the_identity_of_the_dying {Content : Type}
    (death divineIdentity : Content)
    (seen believed : Content → Prop)
    (eyes : seen death)
    (faith : believed divineIdentity)
    (hidden : ¬ seen divineIdentity) :
    death ≠ divineIdentity ∧ believed divineIdentity := by
  exact ⟨fun h => hidden (h ▸ eyes), faith⟩

/-- III.25.1–5, pl-l3d25c2-d1e118. The mode of receiving a revealed article can differ from a teacher’s explicit understanding. -/
theorem veiled_faith_need_not_articulate_every_article {Article : Type}
    (article : Article)
    (teacherAffirms implicitlyBelieves explicitlyKnows : Article → Prop)
    (teaching : teacherAffirms article)
    (trust : ∀ a, teacherAffirms a → implicitlyBelieves a)
    (simpleBeliever : ¬ explicitlyKnows article) :
    ∃ a, implicitlyBelieves a ∧ ¬ explicitlyKnows a := by
  exact ⟨article, trust article teaching, simpleBeliever⟩

/-- III.26.1–5, pl-l3d26c3-d1e118. Faith ranges over matters outside the future good awaited by hope. -/
theorem past_passion_is_believed_without_being_hoped_as_future {Object : Type}
    (passion beatitude : Object)
    (believed future possessed hoped : Object → Prop)
    (faith : believed passion)
    (pastPassion : ¬ future passion)
    (vision : possessed beatitude)
    (anticipation : ∀ x, hoped x → future x ∧ ¬ possessed x) :
    (believed passion ∧ ¬ hoped passion) ∧ ¬ hoped beatitude := by
  exact ⟨⟨faith, fun h => pastPassion (anticipation passion h).1⟩, fun h => (anticipation beatitude h).2 vision⟩

/-- III.27.1–8, pl-l3d27c6-d1e115. Right ordering supplies the connecting premise between distinct commanded objects. -/
theorem neighbor_loved_for_god_presupposes_love_of_god {Agent : Type}
    (lovesNeighborInCharity refersLoveToGod lovesGod : Agent → Prop)
    (ordering : ∀ p, lovesNeighborInCharity p → refersLoveToGod p)
    (finalEnd : ∀ p, refersLoveToGod p → lovesGod p) :
    ∀ p, lovesNeighborInCharity p → lovesGod p := by
  exact fun p loves => finalEnd p (ordering p loves)

/-- III.28.1–4, pl-l3d28c3-d1e112. Benefiting someone is sufficient on the office-of-mercy reading. -/
theorem angelic_mercy_satisfies_the_neighbor_relation {Subject : Type}
    (angel human : Subject)
    (assists neighborOf : Subject → Subject → Prop)
    (needsAid : Subject → Prop)
    (ministry : assists angel human)
    (mercy : ∀ p q, assists p q → neighborOf p q)
    (angelicState : ¬ needsAid angel) :
    neighborOf angel human ∧ ¬ (∀ p q, neighborOf p q → needsAid p) := by
  have relation := mercy angel human ministry
  exact ⟨relation, fun rule => angelicState (rule angel human relation)⟩

/-- III.29.1–3, pl-l3d29c2-d1e121. Finite opportunities for service impose a different scope from the duty of love. -/
theorem universal_charity_need_not_mean_universal_distribution {Neighbor : Type}
    (distant : Neighbor)
    (owedLove receivesThisAid : Neighbor → Prop)
    (scope : ∀ p, owedLove p)
    (limited : ¬ receivesThisAid distant) :
    ¬ (∀ p, owedLove p → receivesThisAid p) := by
  exact fun every => limited (every distant (scope distant))

/-- III.30, pl-l3d30c1-d1e118. The inclusion concerns objects of love, distinct from comparing acts in one mind. -/
theorem loving_friends_and_enemies_strictly_extends_the_scope {Neighbor : Type}
    (enemy : Neighbor)
    (isFriend isEnemy : Neighbor → Prop)
    (hostility : isEnemy enemy)
    (outside : ¬ isFriend enemy) :
    (∀ p, isFriend p → isFriend p ∨ isEnemy p) ∧ (∃ p, (isFriend p ∨ isEnemy p) ∧ ¬ isFriend p) := by
  exact ⟨fun _ h => Or.inl h, enemy, Or.inr hostility, outside⟩

end Lombard
