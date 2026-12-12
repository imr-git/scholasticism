import Scholasticism.Aquinas.MoralSorrow
import Scholasticism.Aquinas.MoralPassivity

namespace Aquinas.TheWoundOfTheHeart

/-- I-II.35.7 arg. 1 and ad 1. The very threat of death can enter both
accounts. Touch and interior appraisal can concern one and the same evil. -/
theorem an_injury_to_life_can_be_the_same_object_for_touch_and_for_interior_grief
    {G : Type} (wound : G) (againstLife touch internalAppraisal bodily interior : G → Prop)
    (danger : againstLife wound) (contact : touch wound) (understood : internalAppraisal wound)
    (bodilyCause : ∀ g, againstLife g → touch g → bodily g)
    (interiorCause : ∀ g, againstLife g → internalAppraisal g → interior g) :
    (bodily wound ∧ interior wound) ∧ ¬ (∀ g, interior g → ¬ againstLife g) := by
  have grief := interiorCause wound danger understood
  exact ⟨⟨bodilyCause wound danger contact,grief⟩,fun all => all wound grief danger⟩

/-- One subject of both passions is appetite. For the external pain
repugnance to the body mediates the repugnance to appetite, whereas
the interior pain bears on appetite under its own description. The
comparison of rank is a further scholastic premise about the two routes. -/
theorem the_same_appetite_can_be_affected_through_the_body_and_in_its_own_right
    {G : Type} (wound : G) (againstBody againstAppetite distresses : G → Prop)
    (directRank mediatedRank directSteps mediatedSteps : Nat) (body : againstBody wound)
    (bridge : ∀ x, againstBody x → againstAppetite x) (elicits : ∀ x, againstAppetite x → distresses x)
    (immediate : directSteps = 0) (bodilyMediation : mediatedSteps = 1)
    (priority : directSteps < mediatedSteps → mediatedRank < directRank) :
    (againstAppetite wound ∧ distresses wound) ∧ mediatedRank < directRank := by
  have repugnant := bridge wound body
  have distress := elicits wound repugnant
  exact ⟨⟨repugnant,distress⟩,priority (by omega)⟩

/-- The representation is that by which one understands the loss. The
loss represented can cause grief without the representation as such
being its object. Greater clarity can yield more knowledge of that loss. -/
theorem grasping_a_loss_through_a_likeness_does_not_make_the_likeness_the_loss_mourned
    {G : Type} (image thing : G) (represents : G → G → Prop) (harm mourned : G → Prop)
    (sign : represents image thing) (realLoss : harm thing) (imageAsSuch : ¬ harm image)
    (awareness : ∀ x y, represents x y → harm y → mourned y) (target : ∀ x, mourned x → harm x)
    (clarity grasps : Nat → Nat) (inner outer : Nat) (finer : clarity outer < clarity inner)
    (measure : ∀ a b, clarity a < clarity b → grasps a < grasps b) :
    (mourned thing ∧ ¬ mourned image ∧ image ≠ thing) ∧ grasps outer < grasps inner := by
  exact ⟨⟨awareness image thing sign realLoss,fun h => imageAsSuch (target image h),
    fun eq => imageAsSuch (eq ▸ realLoss)⟩,measure outer inner finer⟩

/-- Sirach supplies two uses in the article. The authority reads the
proverb as a comparison of gravity. The respondeo uses its universal
wording for inclusion in the range of possible interior apprehension. -/
theorem every_tactile_wound_can_reach_an_interior_appraisal_but_the_converse_fails
    {G : Type} (touch interiorAppraisal : G → Prop) (wound loss : G)
    (contact : touch wound) (extend : ∀ g, touch g → interiorAppraisal g)
    (grasp : interiorAppraisal loss) (beyondTouch : ¬ touch loss) :
    (interiorAppraisal wound ∧ interiorAppraisal loss ∧ wound ≠ loss) ∧
      ¬ (∀ g, interiorAppraisal g → touch g) := by
  have reach := MoralSorrow.interior_apprehension_wider_than_touch touch interiorAppraisal loss extend grasp beyondTouch
  exact ⟨⟨reach.1 wound contact,grasp,fun eq => beyondTouch (eq ▸ contact)⟩,reach.2⟩

/-- Modal inclusion allows an agent to bear a bodily pain willingly.
It entails neither actual grief at each wound nor a ranking of
intensities. Two numerical assignments can agree about the range. -/
theorem the_possible_inward_reception_of_every_wound_does_not_make_every_wound_actually_grieved :
    ∃ (wound possible actual : Bool → Prop) (a b : Bool → Nat),
      (∀ x, wound x → possible x) ∧ (∀ x, actual x → possible x) ∧
      (∃ x, wound x ∧ ¬ actual x) ∧ a false < a true ∧ b true < b false := by
  refine ⟨fun x => x = false,fun _ => True,fun x => x = true,
    fun x => if x then 1 else 0,fun x => if x then 0 else 1,?_⟩
  exact ⟨fun _ _ => trivial,fun _ _ => trivial,⟨false,rfl,by decide⟩,by decide,by decide⟩

/-- Choosing a bodily hardship can secure a more loved interior good.
When instead the wound is also resisted within, its two sources of
distress can augment the burden. The last premise models augmentation
without imposing a universal additive law on the passions. -/
theorem accepting_one_pain_to_avoid_another_allows_interior_joy_or_a_compounded_grief
    {E : Type} (accepted resisted : E) (bodily safeguards inwardJoy inwardGrief : E → Prop)
    (endured : bodily accepted ∧ safeguards accepted) (welcomes : ∀ e, safeguards e → inwardJoy e)
    (other : bodily resisted ∧ inwardGrief resisted) (external total : E → Nat)
    (compound : ∀ e, bodily e → inwardGrief e → external e < total e) :
    (bodily accepted ∧ inwardJoy accepted) ∧ external resisted < total resisted :=
  ⟨⟨endured.1,welcomes accepted endured.2⟩,compound resisted other.1 other.2⟩

/-- Ad 3. A physically corruptive agent in contact with an organ and
the organic character of sensory appetite provide two reasons for
bodily effects. This comparison by itself leaves the formal ranking
of pains open. -/
theorem the_bodily_effect_of_contact_does_not_measure_the_inward_gravity_of_every_pain
    {F : Type} (organic proper : F → Prop) (will sense : F)
    (mind : ¬ organic will) (touch : organic sense) (required : ∀ f, proper f → organic f)
    (corruptsInContact : Prop) (contact : corruptsInContact)
    (physicalInner physicalOuter inwardOuter inwardInner : Nat)
    (effect : corruptsInContact → organic sense → physicalInner < physicalOuter)
    (depth : inwardOuter < inwardInner) :
    (¬ proper will ∧ physicalInner < physicalOuter) ∧
    ¬ (physicalInner < physicalOuter → inwardInner < inwardOuter) := by
  obtain ⟨organ,incorporeal⟩ := MoralPassivity.proper_passion_requires_an_organic_change
    organic proper will sense mind touch required
  have body := effect contact organ
  exact ⟨⟨incorporeal,body⟩,fun rule => Nat.lt_asymm depth (rule body)⟩

/-- In the sed contra Aquinas reads the two proverbial clauses in
parallel. A judgment about one clause does not fix the comparison
of wounds unless the order of the parallel members is preserved. -/
theorem the_parallel_members_of_sirachs_proverb_give_a_ranking_under_an_exegetical_premise
    {M W : Type} (rankOfMalice : M → Nat) (rankOfWound : W → Nat) (corresponds : M → W)
    (named other : M) (heart bodily : W) (parallelHeart : corresponds named = heart)
    (parallelBody : corresponds other = bodily) (reading : rankOfMalice other < rankOfMalice named)
    (parallelism : ∀ a b, rankOfMalice a < rankOfMalice b →
      rankOfWound (corresponds a) < rankOfWound (corresponds b)) :
    rankOfWound bodily < rankOfWound heart ∧ bodily ≠ heart := by
  have rank := parallelism other named reading
  rw [parallelHeart,parallelBody] at rank
  exact ⟨rank,fun eq => (Nat.lt_irrefl _) (eq ▸ rank)⟩


end Aquinas.TheWoundOfTheHeart
