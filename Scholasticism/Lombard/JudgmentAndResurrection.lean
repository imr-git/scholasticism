import Scholasticism.Lombard.MaritalBondAndKinship
namespace Lombard

/-- IV.41.3, pl-l4d41c3-d1e118–125. Conditional reconstruction of the first opinion. SCTA pl-l4d41c3-d1e118, pl-l4d41c3-d1e121. -/
theorem putative_marriage_separates_childrens_status_from_the_bond {Union : Type}
    (unwitting : Union)
    (goodFaith impeded childrenLegitimate valid : Union → Prop)
    (innocence : goodFaith unwitting)
    (kin : impeded unwitting)
    (recognition : ∀ u, goodFaith u → childrenLegitimate u)
    (firstOpinion : ∀ u, impeded u → ¬ valid u) :
    ∃ u, childrenLegitimate u ∧ ¬ valid u := by
  exact ⟨unwitting, recognition unwitting innocence, firstOpinion unwitting kin⟩

/-- IV.42.7, pl-l4d42c7-d1e115–118. The widowhood rule applies again after a second marriage. SCTA pl-l4d42c7-d1e115, pl-l4d42c7-d1e118, pl-l4d42c7-d1e139. -/
theorem renewed_widowhood_defeats_a_two_marriage_ceiling {Person : Type}
    (widow : Person)
    (freeAfterDeath previouslyMarriedTwice mayRemarry : Person → Prop)
    (secondDeath : freeAfterDeath widow)
    (history : previouslyMarriedTwice widow)
    (pauline : ∀ p, freeAfterDeath p → mayRemarry p) :
    ¬ (∀ p, previouslyMarriedTwice p → ¬ mayRemarry p) := by
  intro limit
  exact limit widow history (pauline widow secondDeath)

/-- IV.43.6, pl-l4d43c6-d1e115–180. Both exegetical models deliver the same endpoint. SCTA pl-l4d43c6-d1e115, pl-l4d43c6-d1e121, pl-l4d43c6-d1e136, pl-l4d43c6-d1e162, pl-l4d43c6-d1e171, pl-l4d43c6-d1e180. -/
theorem immortality_of_survivors_does_not_decide_intervening_death {Reading : Type}
    (instantDeath immediateChange : Reading)
    (immortal diesFirst : Reading → Prop)
    (one : immortal instantDeath ∧ diesFirst instantDeath)
    (other : immortal immediateChange ∧ ¬ diesFirst immediateChange) :
    ¬ (∀ r, immortal r → diesFirst r) ∧ ¬ (∀ r, immortal r → ¬ diesFirst r) := by
  exact ⟨fun h => other.2 (h immediateChange other.1), fun h => h instantDeath one.1 one.2⟩

/-- IV.44.2, pl-l4d44c2-d1e112–118. Identity of the body is distinguished from identity of assigned member. SCTA pl-l4d44c2-d1e112, pl-l4d44c2-d1e118, pl-l4d44c3-d1e121, pl-l4d44c3-d1e124. -/
theorem restoration_to_one_body_need_not_restore_each_part_location {Matter Part Person : Type}
    (piece : Matter)
    (beforePart afterPart : Matter → Part)
    (beforeBody afterBody : Matter → Person)
    (sameBody : beforeBody piece = afterBody piece)
    (redistributed : beforePart piece ≠ afterPart piece) :
    ¬ (∀ m, beforeBody m = afterBody m → beforePart m = afterPart m) := by
  intro places
  exact redistributed (places piece sameBody)

/-- IV.45.4, pl-l4d45c4-d1e115–121. Lombard marks the faster-release explanation as one possibility. SCTA pl-l4d45c4-d1e115, pl-l4d45c4-d1e121. -/
theorem speed_of_release_can_differ_while_fullness_is_equal {Person : Type}
    (wealthy poor : Person)
    (delay fullness : Person → Nat)
    (speed : delay wealthy ≠ delay poor)
    (release : fullness wealthy = fullness poor) :
    ¬ (∀ p q, fullness p = fullness q → delay p = delay q) := by
  intro proportion
  exact speed (proportion wealthy poor release)

/-- IV.46.5, The visibility of one aspect does not decide the visibility of the other. SCTA pl-l4d46c5-d1e143. -/
theorem hidden_equity_distinguishes_manifestation_from_divine_simplicity {Work : Type}
    (work : Work)
    (manifestMercy manifestEquity : Work → Prop)
    (unity : Prop)
    (simplicity : unity)
    (clemency : manifestMercy work)
    (hidden : ¬ manifestEquity work) :
    unity ∧ ¬ (∀ w, manifestMercy w → manifestEquity w) := by
  exact ⟨simplicity, fun h => hidden (h work clemency)⟩

/-- IV.47.3, pl-l4d47c3-d1e115–158. Two classes outside the restricted examination have opposite ends. SCTA pl-l4d47c3-d1e115, pl-l4d47c3-d1e130, pl-l4d47c3-d1e158. -/
theorem absence_of_examination_does_not_decide_final_destiny {Person : Type}
    (perfect condemned : Person)
    (examined reigns : Person → Prop)
    (saint : ¬ examined perfect ∧ reigns perfect)
    (loss : ¬ examined condemned ∧ ¬ reigns condemned) :
    ¬ (∀ p, ¬ examined p → reigns p) ∧ ¬ (∀ p, ¬ examined p → ¬ reigns p) := by
  exact ⟨fun h => loss.2 (h condemned loss.1), fun h => h perfect saint.1 saint.2⟩

/-- IV.48.1, pl-l4d48c1-d1e115–118. The joy of the divine vision supplies the distinguishing condition. SCTA pl-l4d48c1-d1e118, pl-l4d48c2-d1e124, pl-l4d48c2-d1e137. -/
theorem the_judges_visible_humanity_need_not_confer_beatific_sight {Person : Type}
    (wicked : Person)
    (seesHumanity seesDivinity rejoices : Person → Prop)
    (appears : seesHumanity wicked)
    (grief : ¬ rejoices wicked)
    (vision : ∀ p, seesDivinity p → rejoices p) :
    ∃ p, seesHumanity p ∧ ¬ seesDivinity p := by
  exact ⟨wicked, appears, fun h => grief (vision wicked h)⟩

/-- IV.49.3, pl-l4d49c3-d1e115–143. Extensional equality does not determine intensity. SCTA pl-l4d49c3-d1e118, pl-l4d49c3-d1e130, pl-l4d49c3-d1e143. -/
theorem equal_objects_of_joy_need_not_equal_its_degree {Person Good : Type}
    (first second : Person)
    (enjoys : Person → Good → Prop)
    (degree : Person → Nat)
    (commonGoods : ∀ g, enjoys first g ↔ enjoys second g)
    (unequal : degree first ≠ degree second) :
    ¬ (∀ p q, (∀ g, enjoys p g ↔ enjoys q g) → degree p = degree q) := by
  intro rule
  exact unequal (rule first second commonGoods)

/-- IV.50.1, pl-l4d50c1-d1e118–152. The temporal condition distinguishes will, penalty, and further desert. SCTA pl-l4d50c1-d1e118, pl-l4d50c1-d1e124, pl-l4d50c1-d1e128, pl-l4d50c1-d1e131, pl-l4d50c1-d1e134, pl-l4d50c1-d1e146, pl-l4d50c1-d1e149, pl-l4d50c1-d1e152. -/
theorem continued_evil_will_after_death_does_not_accrue_new_demerit {Person : Type}
    (damned : Person)
    (evilWill wayfarer newDemerit : Person → Prop)
    (willPersists : evilWill damned)
    (afterDeath : ¬ wayfarer damned)
    (timeOfMerit : ∀ p, newDemerit p → wayfarer p) :
    ∃ p, evilWill p ∧ ¬ newDemerit p := by
  exact ⟨damned, willPersists, fun h => afterDeath (timeOfMerit damned h)⟩

end Lombard
