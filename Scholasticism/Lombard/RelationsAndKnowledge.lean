import Scholasticism.Lombard.PersonalNames
namespace Lombard

/-- I.28.1–5. The proceeding Spirit supplies the case distinguishing innascibility from simple nonbirth. -/
theorem nonbirth_is_weaker_than_absence_of_origin {Person : Type}
    (father son spirit : Person)
    (born : Person → Prop)
    (fromPerson : Person → Person → Prop)
    (unique : ∀ p, born p → p = son)
    (spiritDistinct : spirit ≠ son)
    (fromFather : fromPerson spirit father)
    (unoriginate : ∀ p, ¬ fromPerson father p) :
    (∃ p, ¬ born p ∧ (∃ q, fromPerson p q)) ∧ ¬ fromPerson father spirit := by
  exact ⟨⟨spirit, fun h => spiritDistinct (unique spirit h), father, fromFather⟩, unoriginate spirit⟩

/-- I.29.1–4. Both persons have the notion at issue; neither of their mutually exclusive personal properties has this extent. -/
theorem common_spiration_excludes_two_private_notions {Person Notion : Type}
    (father son : Person)
    (spiration paternity filiation : Notion)
    (bears : Person → Notion → Prop)
    (fatherSpirates : bears father spiration)
    (sonSpirates : bears son spiration)
    (noPaternity : ¬ bears son paternity)
    (noFiliation : ¬ bears father filiation) :
    spiration ≠ paternity ∧ spiration ≠ filiation := by
  exact ⟨fun h => noPaternity (h ▸ sonSpirates), fun h => noFiliation (h ▸ fatherSpirates)⟩

/-- I.30.1–2. Holding the donor’s state fixed exhibits a change in the temporal relation of gift. -/
theorem self_gift_changes_the_relation_to_a_recipient {Time State : Type}
    (earlier later : Time)
    (donorState : Time → State)
    (receives givenToRecipient : Time → Prop)
    (before : ¬ receives earlier)
    (afterGift : receives later)
    (denomination : ∀ t, givenToRecipient t ↔ receives t)
    (immutable : ∀ t u, donorState t = donorState u) :
    ¬ givenToRecipient earlier ∧ givenToRecipient later ∧ donorState earlier = donorState later := by
  exact ⟨fun h => before ((denomination earlier).mp h), (denomination later).mpr afterGift, immutable earlier later⟩

/-- I.31.1–6. Reverse the equality of essence to derive the converse relative judgment. -/
theorem reciprocal_equality_has_one_essential_ground {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (equalInPerfection : Person → Person → Prop)
    (shared : nature father = nature son)
    (ground : ∀ x y, nature x = nature y → equalInPerfection x y) :
    equalInPerfection son father ∧ equalInPerfection father son := by
  exact ⟨ground son father shared.symm, ground father son shared⟩

/-- I.32.1–6. Exclude a reading making the Father a recipient of his own essential being from the Son. -/
theorem begotten_wisdom_does_not_constitute_the_father {Person : Type}
    (father son : Person)
    (fromPerson : Person → Person → Prop)
    (dependsForWisdom : Prop)
    (lovesEssentially : Person → Prop)
    (substantialReading : dependsForWisdom → fromPerson father son)
    (unoriginate : ∀ p, ¬ fromPerson father p)
    (essentialLove : ∀ p, lovesEssentially p) :
    ¬ dependsForWisdom ∧ lovesEssentially father ∧ lovesEssentially son := by
  exact ⟨fun h => unoriginate son (substantialReading h), essentialLove father, essentialLove son⟩

/-- I.33.1–2. Real nonaddition and selective personal incidence have different types in the reconstruction. -/
theorem intrinsic_relation_determines_its_personal_bearer {Person Property Reality : Type}
    (father son : Person)
    (paternity : Property)
    (reality : Person → Reality)
    (signifies : Property → Reality)
    (inheres : Property → Person → Prop)
    (hasPaternity : inheres paternity father)
    (simple : ∀ r p, inheres r p → signifies r = reality p)
    (onlyFather : ∀ p, inheres paternity p → p = father)
    (distinct : son ≠ father) :
    signifies paternity = reality father ∧ ¬ inheres paternity son := by
  exact ⟨simple paternity father hasPaternity, fun h => distinct (onlyFather son h)⟩

/-- I.34.1–5. The power and wisdom named in different persons pass by the equality of their nature. -/
theorem appropriation_leaves_common_perfections_entire {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (power wisdom : Nature → Prop)
    (one : nature father = nature son)
    (mighty : power (nature father))
    (wise : wisdom (nature son)) :
    power (nature son) ∧ wisdom (nature father) := by
  exact ⟨one ▸ mighty, one ▸ wise⟩

/-- I.35.1–9. Conditional separation of knowledge and foreknowledge under the supposition of no futures. -/
theorem knowledge_can_remain_without_a_future_object {Object : Type}
    (god : Object)
    (known foreknown future : Object → Prop)
    (selfKnowledge : known god)
    (restriction : ∀ x, foreknown x → future x)
    (counterfactual : ∀ x, ¬ future x) :
    (∃ x, known x) ∧ ¬ (∃ x, foreknown x) := by
  exact ⟨⟨god, selfKnowledge⟩, fun ⟨x, h⟩ => counterfactual x (restriction x h)⟩

/-- I.36.1–4. The scope of divine knowledge exceeds the goods causally from God. -/
theorem known_evil_is_not_a_prepared_product {Object : Type}
    (malice : Object)
    (known prepared good : Object → Prop)
    (omniscience : known malice)
    (privation : ¬ good malice)
    (work : ∀ x, prepared x → good x) :
    ∃ x, known x ∧ ¬ prepared x := by
  exact ⟨malice, omniscience, fun h => privation (work malice h)⟩

/-- I.36.5. The heavens witness that being from the maker is wider than substantial origin. -/
theorem from_god_is_wider_than_of_his_substance {Being : Type}
    (heavens : Being)
    (fromGod ofSubstance made : Being → Prop)
    (creation : made heavens)
    (maker : ∀ x, made x → fromGod x)
    (createdNature : ∀ x, made x → ¬ ofSubstance x)
    (generation : ∀ x, ofSubstance x → fromGod x) :
    (∀ x, ofSubstance x → fromGod x) ∧ (∃ x, fromGod x ∧ ¬ ofSubstance x) := by
  exact ⟨generation, heavens, maker heavens creation, createdNature heavens creation⟩

end Lombard
