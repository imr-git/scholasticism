import Scholasticism.Lombard.EndsAndElicitedActsArguments
import Scholasticism.Aquinas.MoralIntention
import Scholasticism.Aquinas.WillingTheGoodAndItsMeans
import Scholasticism.Aquinas.EnjoymentAndItsEnd

namespace Aquinas.OneIntentionAndSeveralGoods

/-- I–II.12.3 arg. 1, co., ad 1. The preparation of medicine is a proximate end. Health is further. The uniqueness of the ultimate object is compatible with the ordered plurality of objects of this particular act. -/
theorem one_treatment_can_intend_the_preparation_and_the_health_without_two_last_ends {Act End : Type}
    (treatment : Act)
    (preparation health : End)
    (intends : Act → End → Prop)
    (through : Act → End → End → Prop)
    (ultimate : End → Prop)
    (order : through treatment preparation health)
    (near : ∀ a x y, through a x y → intends a x)
    (far : ∀ a x y, through a x y → intends a y)
    (distinct : preparation ≠ health)
    (oneLast : ∀ x y, ultimate x → ultimate y → x = y) :
    (∃ x y, x ≠ y ∧ intends treatment x ∧ intends treatment y) ∧ ¬ (ultimate preparation ∧ ultimate health) := by
  have both := Aquinas.MoralIntention.simultaneous_intentions intends through treatment preparation health order near far distinct
  exact ⟨both,fun h => distinct (oneLast _ _ h.1 h.2)⟩

/-- I–II.12.3 arg. 1 and ad 1, compared with Lombard II.38.3. Eating to preach and preaching for the kingdom place temporal sustenance inside one practical order while excluding it as a rival ultimate end. -/
theorem subordinating_food_to_preaching_realizes_the_distinction_in_augustines_prohibition {End : Type}
    (eating preaching kingdom : End)
    (forSake : End → End → Prop)
    (ultimate : End → Prop)
    (food : forSake eating preaching)
    (mission : forSake preaching kingdom)
    (distinct : preaching ≠ kingdom)
    (further : eating ≠ kingdom)
    (chain : ∀ x y z, forSake x y → forSake y z → forSake x z)
    (limit : ∀ x y, ultimate x → forSake x y → x = y) :
    forSake eating kingdom ∧ ¬ ultimate eating ∧ ¬ ultimate preaching := by
  obtain ⟨endOfFood,no⟩ := Lombard.eating_for_preaching_is_compatible_with_a_single_ultimate_end eating preaching kingdom forSake ultimate food mission distinct chain limit
  exact ⟨endOfFood,fun x => further (limit _ _ x endOfFood),no⟩

/-- I–II.12.3 s.c., co. Nature’s one tongue serves taste and speech. Aquinas compares an art that prefers something because it is serviceable for more purposes. The two uses can explain a preference even when neither use serves the other. -/
theorem one_instrument_can_be_selected_on_account_of_two_independent_benefits {Benefit Instrument : Type}
    (tongue alternative : Instrument)
    (taste speech : Benefit)
    (serves : Instrument → Benefit → Prop)
    (ordered : Benefit → Benefit → Prop)
    (comparable preferred : Instrument → Instrument → Prop)
    (bothUses : serves tongue taste ∧ serves tongue speech)
    (oneUse : serves alternative taste ∧ ¬ serves alternative speech)
    (independent : ¬ ordered taste speech ∧ ¬ ordered speech taste)
    (otherwiseEqual : comparable tongue alternative)
    (moreUseful : ∀ x y, comparable x y → serves x taste → serves x speech → serves y taste → ¬ serves y speech → preferred x y) :
    preferred tongue alternative ∧ taste ≠ speech ∧ ¬ (∀ x a b, serves x a → serves x b → (ordered a b ∨ ordered b a)) := by
  have d : taste ≠ speech := fun eq => oneUse.2 (eq ▸ oneUse.1)
  exact ⟨moreUseful _ _ otherwiseEqual bothUses.1 bothUses.2 oneUse.1 oneUse.2,d,fun all => (all _ _ _ bothUses.1 bothUses.2).elim independent.1 independent.2⟩

/-- I–II.12.3 arg. 2–3 and replies. Acquiring wine and acquiring clothing fall under the one intended description of gain. Their difference as things does not contradict unity under the description presented to the will. -/
theorem separate_goods_can_be_intended_as_one_under_a_common_description {Aspect Good : Type}
    (wine clothing : Good)
    (gain : Aspect)
    (under : Good → Aspect)
    (chosen : Good → Prop)
    (considered : Aspect → Prop)
    (first : under wine = gain)
    (second : under clothing = gain)
    (different : wine ≠ clothing)
    (goods : chosen wine ∧ chosen clothing)
    (oneAccount : ∀ x, chosen x → considered (under x)) :
    (∃ a b, a ≠ b ∧ chosen a ∧ chosen b ∧ under a = under b) ∧ considered gain ∧ ¬ (∀ a b, under a = under b → a = b) := by
  have same := first.trans second.symm
  exact ⟨⟨wine,clothing,different,goods.1,goods.2,same⟩,first ▸ oneAccount _ goods.1,fun all => different (all _ _ same)⟩

/-- I–II.12.3 ad 2. Aquinas distinguishes converging constituents of one state from goods falling under one general description. His example is a due proportion of heat and cold in health. Their joint contribution can be necessary for this proportion without making the constituents identical. -/
theorem the_constituents_of_a_balanced_state_can_share_one_end_without_becoming_identical {Condition Factor : Type}
    (balanced deficient : Condition)
    (heat cold : Factor)
    (due : Condition → Factor → Prop)
    (rightBalance : Condition → Prop)
    (joint : ∀ c, rightBalance c ↔ due c heat ∧ due c cold)
    (proportioned : due balanced heat ∧ due balanced cold)
    (uneven : due deficient heat ∧ ¬ due deficient cold) :
    rightBalance balanced ∧ ¬ rightBalance deficient ∧ heat ≠ cold ∧ ¬ (∀ c, due c heat → rightBalance c) := by
  have no : ¬ rightBalance deficient := fun h => uneven.2 ((joint _).1 h).2
  exact ⟨(joint _).2 proportioned,no,fun eq => uneven.2 (eq ▸ uneven.1),fun all => no (all _ uneven.1)⟩

/-- I–II.12.4 arg. 1–2, s.c., co. and ad 1–2. Bare attention to either of two objects yields distinct acts when their objects differ. Within a single instrumental act the window and the person seen through it can be present together. -/
theorem seeing_a_window_as_an_object_and_using_it_to_see_a_passerby_count_acts_under_different_descriptions {Act Object : Type}
    (bareWindow barePasser throughWindow : Act)
    (window passer : Object)
    (focus : Act → Object)
    (bearsOn : Act → Object → Prop)
    (willingFor : Act → Object → Object → Prop)
    (one : focus bareWindow = window)
    (two : focus barePasser = passer)
    (different : window ≠ passer)
    (instrumental : willingFor throughWindow window passer)
    (material : ∀ a x y, willingFor a x y → bearsOn a x)
    (reason : ∀ a x y, willingFor a x y → bearsOn a y) :
    bareWindow ≠ barePasser ∧ (∃ a, bearsOn a window ∧ bearsOn a passer) ∧ ¬ (∀ a x y, bearsOn a x → bearsOn a y → x = y) := by
  have both := Aquinas.MoralIntention.one_movement_toward_means_under_end willingFor bearsOn throughWindow window passer instrumental material reason
  obtain ⟨a,oneAct⟩ := both
  exact ⟨fun eq => different (one.symm.trans ((congrArg focus eq).trans two)),⟨a,oneAct⟩,fun all => different (all a window passer oneAct.1 oneAct.2)⟩

/-- I–II.12.4 arg. 3 and ad 3. The description of choice takes movement toward a selected means. Intention takes its direction to the end. An earlier intention without any settled means rules out identifying the descriptions simply, even where one later act realizes both. -/
theorem the_end_can_be_intended_before_any_particular_means_is_selected {Act End Means : Type}
    (before after : Act)
    (medicine : Means)
    (health : End)
    (intends : Act → End → Prop)
    (chooses : Act → Means → Prop)
    (aim : intends before health)
    (unsettled : ¬ (∃ m, chooses before m))
    (choice : chooses after medicine)
    (forHealth : intends after health) :
    (intends after health ∧ chooses after medicine) ∧ before ≠ after ∧ ¬ (∀ a, intends a health → (∃ m, chooses a m)) := by
  exact ⟨⟨forHealth,choice⟩,fun eq => unsettled ⟨medicine,eq ▸ choice⟩,fun all => unsettled (all _ aim)⟩

/-- I–II.12.5 arg. 1, arg. 3, s.c., co., ad 1 and ad 3. An animal naturally pursues its food. The principal mode requires ordering movements as means to an end. A subject may exhibit the former without meeting the latter’s rational condition. -/
theorem aiming_by_instinct_and_ordering_ones_own_means_are_unequal_conditions {Agent : Type}
    (animal : Agent)
    (beast instinct directed principalAim orders rational seeksFood : Agent → Prop)
    (brute : beast animal)
    (natural : ∀ a, beast a → instinct a)
    (motion : ∀ a, instinct a → directed a)
    (ruler : ∀ a, principalAim a → orders a)
    (deliberation : ∀ a, orders a → rational a)
    (limit : ∀ a, beast a → ¬ rational a)
    (appetite : seeksFood animal) :
    (seeksFood animal ∧ directed animal ∧ ¬ principalAim animal) ∧ ¬ (∀ a, seeksFood a → principalAim a) := by
  obtain ⟨goes,no⟩ := Aquinas.MoralIntention.animal_intends_as_moved beast instinct directed principalAim orders rational animal brute natural motion ruler deliberation limit
  exact ⟨⟨appetite,goes,no⟩,fun all => no (all _ appetite)⟩

/-- I–II.12.5 arg. 2 and ad 2. Enjoyment involves the repose of appetite in an end. Principal intention further involves directing a movement in light of means to the end. Sensory repose without this additional order defeats the objection from animal enjoyment. -/
theorem enjoyment_in_the_attained_food_does_not_require_the_prior_comparison_of_means {Agent : Type}
    (person animal : Agent)
    (perceives understands free rests enjoys perfected principalAim : Agent → Prop)
    (broad : ∀ a, enjoys a ↔ perceives a ∧ rests a)
    (full : ∀ a, perfected a ↔ enjoys a ∧ understands a ∧ free a)
    (human : perceives person ∧ rests person ∧ understands person ∧ free person)
    (sensitive : perceives animal ∧ rests animal)
    (instinct : ¬ understands animal)
    (principal : ∀ a, principalAim a → understands a) :
    (perfected person ∧ enjoys animal ∧ ¬ perfected animal) ∧ ¬ principalAim animal ∧ ¬ (∀ a, enjoys a → principalAim a) := by
  obtain ⟨humanRest, animalRest, limited, _⟩ := Aquinas.EnjoymentAndItsEnd.perfect_and_imperfect_enjoyment_reconcile_the_two_augustinian_witnesses person animal perceives understands free rests enjoys perfected broad full human sensitive instinct
  have no : ¬ principalAim animal := fun h => instinct (principal _ h)
  exact ⟨⟨humanRest,animalRest,limited⟩,no,fun all => no (all _ animalRest)⟩

/-- I–II.12.4 co. Aquinas draws the analogy from assent to a conclusion because of its principles. Reuse the analysis in I–II.8.3. What can be grasped in two independent considerations can also belong to one act when presented under the relation of reason to conclusion. -/
theorem one_assent_in_a_demonstration_can_include_its_reason_without_collapsing_the_two_objects {Act Object : Type}
    (prior proofAct : Act)
    (principle conclusion : Object)
    (grasps : Act → Object → Prop)
    (because : Act → Object → Object → Prop)
    (known : grasps prior principle)
    (openCase : ¬ grasps prior conclusion)
    (inference : because proofAct conclusion principle)
    (assent : ∀ a x y, because a x y → grasps a x ∧ grasps a y) :
    (principle ≠ conclusion ∧ prior ≠ proofAct) ∧ (∃ a, grasps a principle ∧ grasps a conclusion) ∧ ¬ (∀ a, grasps a principle → grasps a conclusion) := by
  obtain ⟨different,apart,first,second,fails⟩ := Aquinas.WillingTheGoodAndItsMeans.an_assent_to_a_conclusion_can_include_its_principle_although_the_principle_can_be_grasped_alone prior proofAct principle conclusion grasps because known openCase inference assent
  exact ⟨⟨different,apart⟩,⟨proofAct,first,second⟩,fails⟩

end Aquinas.OneIntentionAndSeveralGoods
