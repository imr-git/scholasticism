import Scholasticism.Aquinas.MoralGoodness

namespace Aquinas.TheThingUsedAndTheObjectOfTheChoice

/-- I–II.18.2, objection 1 and reply 1. A thing can be good in itself while one of its uses lacks the proportion required by reason. The same thing supplies a counterexample to making intrinsic goodness settle every use. -/
theorem the_same_good_thing_can_be_suited_to_one_use_and_unsuited_to_another {Act Thing : Type}
    (thing : Thing)
    (ownUse takingAnothers : Act)
    (objectOf : Act → Thing)
    (goodInItself : Thing → Prop)
    (fits : Thing → Act → Prop)
    (object : objectOf ownUse = thing ∧ objectOf takingAnothers = thing)
    (good : goodInItself thing)
    (fitting : fits thing ownUse)
    (illUsed : ¬ fits thing takingAnothers) :
    ownUse ≠ takingAnothers ∧ ¬ (∀ a, goodInItself (objectOf a) → fits (objectOf a) a) := by
  have bad : ¬ fits (objectOf takingAnothers) takingAnothers := by simpa only [object.2] using illUsed
  have g : goodInItself (objectOf takingAnothers) := by simpa only [object.2] using good
  exact ⟨fun eq => illUsed (eq ▸ fitting),fun rule => bad (rule _ g)⟩

/-- I–II.18.2, objection 2 and reply 2. The object is the matter about which an act is exercised. It specifies the act through its formal description. Two choices can therefore concern one physical thing yet have distinct species. -/
theorem different_formal_objects_can_distinguish_acts_involving_the_same_material_thing {Act Kind Object Thing : Type}
    (use take : Act)
    (material : Act → Thing)
    (formalObject : Act → Object)
    (species : Act → Kind)
    (specifies : Object → Kind)
    (sameThing : material use = material take)
    (formal : ∀ a, species a = specifies (formalObject a))
    (difference : specifies (formalObject use) ≠ specifies (formalObject take)) :
    material use = material take ∧ species use ≠ species take := by
  exact ⟨sameThing,fun eq => difference ((formal use).symm.trans (eq.trans (formal take)))⟩

/-- I–II.18.2 s.c. Hosea 9:10 places the people at Baal Peor and describes their likeness to what they loved. Aquinas joins that testimony to a premise about why the worshippers are judged: it is through their disordered act. Generalization beyond the instance requires a moral account of proportion. -/
theorem hoseas_worshippers_and_what_they_love_supply_a_case_of_malformation_by_an_object {Act Object Person : Type}
    (worshipper : Person)
    (idol : Object)
    (loves : Person → Object → Prop)
    (worship : Person → Object → Act)
    (abominable : Person → Prop)
    (disordered : Act → Prop)
    (history : loves worshipper idol ∧ abominable worshipper)
    (moralGround : ∀ p obj, loves p obj → abominable p → disordered (worship p obj)) :
    ∃ p obj, loves p obj ∧ disordered (worship p obj) := by
  exact ⟨worshipper,idol,history.1,moralGround _ _ history.1 history.2⟩

/-- I–II.18.2 co. The object determines species as a terminus specifies movement. Apply that rule to a fitting use and to taking what belongs to another. The first goodness is limited to the species of the deed. -/
theorem a_fitting_object_gives_the_first_goodness_and_an_unfitting_object_a_specific_defect {Act Kind Object : Type}
    (ownUse wrongfulTaking : Act)
    (objectOf : Act → Object)
    (specifies : Object → Kind)
    (kind : Act → Kind)
    (fitting : Kind → Prop)
    (own anothers : Object)
    (how : ∀ a, kind a = specifies (objectOf a))
    (uses : objectOf ownUse = own)
    (takes : objectOf wrongfulTaking = anothers)
    (suitable : fitting (specifies own))
    (unsuitable : ¬ fitting (specifies anothers)) :
    fitting (kind ownUse) ∧ ¬ fitting (kind wrongfulTaking) := by
  have first := Aquinas.MoralGoodness.object_gives_first_moral_determination objectOf specifies kind fitting ownUse own uses how suitable
  exact ⟨first,by simpa only [how wrongfulTaking,takes] using unsuitable⟩

/-- I–II.18.2 arg. 3 and ad 3. Distinguish food considered before alteration, when the power operates on it, from food considered after alteration as its effect. Also distinguish being moved by a desirable object from producing that object. -/
theorem food_can_be_the_object_before_it_is_the_effect_of_assimilation {Object Stage : Type}
    (before after : Stage)
    (food : Object)
    (operatesOn produced : Stage → Object → Prop)
    (matter : operatesOn before food)
    (unaltered : ¬ produced before food)
    (assimilated : produced after food) :
    before ≠ after ∧ ¬ (∀ t obj, operatesOn t obj → produced t obj) := by
  exact ⟨fun equal => unaltered (equal.symm ▸ assimilated),fun all => unaltered (all before food matter)⟩

/-- I–II.18.2 ad 3. In a power directed to production, suitability for inducing the good effect is attributable to the operation. A possible good result need not already exist to characterize this suitability. -/
theorem an_operations_proportion_to_its_result_can_be_present_before_the_result_exists {Act Result : Type}
    (act : Act)
    (goal : Result)
    (apt : Act → Result → Prop)
    (goodResult realized : Result → Prop)
    (goodInThisRespect : Act → Prop)
    (capacity : apt act goal)
    (endGood : goodResult goal)
    (future : ¬ realized goal)
    (proportion : ∀ a, (∃ e, apt a e ∧ goodResult e) → goodInThisRespect a) :
    goodInThisRespect act ∧ ¬ (∀ a e, apt a e → goodInThisRespect a → realized e) := by
  have fitted := proportion act ⟨goal,capacity,endGood⟩
  exact ⟨fitted,fun rule => future (rule _ _ capacity fitted)⟩

/-- I–II.18.2 ad 3. The objector treats human action as if its object were always the product of an active power. Appetite is also passive to an apprehended desirable object and can initiate action on that basis. -/
theorem the_desirable_object_can_move_appetite_without_having_been_produced_by_its_act {Act Object : Type}
    (desirable : Object)
    (pursuit : Act)
    (elicits : Object → Act → Prop)
    (product : Act → Object → Prop)
    (attraction : elicits desirable pursuit)
    (priorGood : ¬ product pursuit desirable) :
    ¬ (∀ obj a, elicits obj a → product a obj) := by
  exact fun trans => priorGood (trans desirable pursuit attraction)

end Aquinas.TheThingUsedAndTheObjectOfTheChoice
