import Scholasticism.Aquinas.ContactDesireAndTheTimeOfBodilyMovement

namespace Aquinas.Prima

/-- ST I. 105.3, arg. 1 The immanence of intellectual activity. -/
theorem an_act_of_understanding_can_remain_in_its_subject_while_the_subject_receives_its_capacity_from_another
    (Being Act : Type)
    (mind giver : Being)
    (thought : Act)
    (inSubject : Act → Being → Prop)
    (empowers : Being → Being → Prop)
    (immanent : inSubject thought mind)
    (gift : empowers giver mind)
    (two : giver ≠ mind)
    : (inSubject thought mind ∧ (∃ a, a ≠ mind ∧ empowers a mind)) ∧ ¬ (∀ a, empowers a mind → a = mind) := by
  exact ⟨⟨immanent,⟨giver,two,gift⟩⟩,fun all => two (all _ gift)⟩

/-- ST I. 105.3, arg. 2 The sufficiency attributed to intellectual light. -/
theorem an_intellectual_light_present_in_a_learner_does_not_supply_every_missing_determinate_likeness
    (Mind Object : Type)
    (learner : Mind)
    (question : Object)
    (light : Mind → Prop)
    (hasLikeness knows : Mind → Object → Prop)
    (gift : light learner)
    (absent : ¬ hasLikeness learner question)
    (need : ∀ m item, knows m item → hasLikeness m item)
    : (light learner ∧ ¬ knows learner question) ∧ ¬ (∀ m item, light m → knows m item) := by
  have n := fun k => absent (need _ _ k)
  exact ⟨⟨gift,n⟩,fun all => n (all _ _ gift)⟩

/-- ST I. 105.3, arg. 3 The cause of knowledge and the object known. -/
theorem an_intellect_may_be_moved_by_a_cause_which_it_cannot_comprehend_as_an_object
    (Being : Type)
    (god mind : Being)
    (bestows moves knowsEssence : Being → Being → Prop)
    (given : bestows god mind)
    (action : ∀ a b, bestows a b → moves a b)
    (excess : ¬ knowsEssence mind god)
    : (moves god mind ∧ ¬ knowsEssence mind god) ∧ ¬ (∀ a b, moves a b → knowsEssence b a) := by
  have h := action _ _ given
  exact ⟨⟨h,excess⟩,fun all => excess (all _ _ h)⟩

/-- ST I. 105.3, s. c. Who teaches humans knowledge?. -/
theorem the_psalms_teacher_of_human_beings_supports_both_an_inference_to_divine_knowledge_and_a_distinct_inference_to_a_learner_being_moved
    (Being : Type)
    (god learner : Being)
    (teaches moves : Being → Being → Prop)
    (knows : Being → Prop)
    (witness : teaches god learner)
    (master : ∀ a b, teaches a b → knows a)
    (learning : ∀ a b, teaches a b → moves a b)
    : knows god ∧ moves god learner := by
  exact ⟨master _ _ witness,learning _ _ witness⟩

/-- ST I. 105.3, co. The capacity and its determinate act. -/
theorem supplying_an_intellectual_power_and_imprinting_a_likeness_give_distinct_grounds_for_calling_god_a_mover_of_the_intellect
    (Being Mind : Type)
    (god : Being)
    (pupil : Mind)
    (givesPower givesSpecies moves : Being → Mind → Prop)
    (faculty : givesPower god pupil)
    (likeness : givesSpecies god pupil)
    (byPower : ∀ a b, givesPower a b → moves a b)
    (bySpecies : ∀ a b, givesSpecies a b → moves a b)
    : (givesPower god pupil ∧ givesSpecies god pupil) ∧ moves god pupil ∧ (∀ a b, givesPower a b ∨ givesSpecies a b → moves a b) := by
  have h := giving_intellectual_power_and_species_moves_the_created_intellect Being Mind god pupil givesPower givesSpecies moves faculty likeness (fun a b p _ => byPower a b p)
  exact ⟨⟨faculty,likeness⟩,h,fun a b e => e.elim (byPower a b) (bySpecies a b)⟩

/-- ST I. 105.3, co. The source of the two derivations. -/
theorem an_intelligible_ratio_derived_from_god_can_ground_an_act_of_knowing_in_a_mind_and_actual_subsistence_in_a_creature_without_identifying_the_two_recipients
    (Being Ratio : Type)
    (god mind thing : Being)
    (pattern : Ratio)
    (derives : Being → Ratio → Being → Prop)
    (asKnown asExisting : Being → Ratio → Prop)
    (source : derives god pattern mind ∧ derives god pattern thing)
    (knowing : asKnown mind pattern)
    (reality : asExisting thing pattern)
    (distinction : mind ≠ thing)
    : (∃ g, derives g pattern mind ∧ derives g pattern thing) ∧ (asKnown mind pattern ∧ asExisting thing pattern) ∧ ¬ (∀ p q, asKnown p pattern → asExisting q pattern → p = q) := by
  exact ⟨⟨god,source⟩,⟨knowing,reality⟩,fun h => distinction (h _ _ knowing reality)⟩

/-- ST I. 105.3, ad 1 An act in the intellect as secondary cause. -/
theorem the_created_understanding_and_its_first_cause_can_each_account_for_the_same_immanent_act_at_a_different_level
    (Being Act : Type)
    (giver thinker : Being)
    (thought : Act)
    (immanent : Act → Being → Prop)
    (gives : Being → Being → Prop)
    (primary secondary : Being → Act → Prop)
    (act : immanent thought thinker)
    (power : gives giver thinker)
    (own : ∀ a b, immanent a b → secondary b a)
    (first : ∀ g b a, gives g b → secondary b a → primary g a)
    : immanent thought thinker ∧ secondary thinker thought ∧ primary giver thought := by
  have h := own _ _ act
  exact ⟨act,h,first _ _ _ power h⟩

/-- ST I. 105.3, ad 2 A sufficient secondary principle. -/
theorem sufficiency_of_the_light_and_the_likeness_together_is_compatible_with_both_being_received_from_a_first_principle
    (Mind : Type)
    (learner : Mind)
    (light likeness knows received : Mind → Prop)
    (endowment : light learner ∧ likeness learner)
    (sufficiency : ∀ m, light m → likeness m → knows m)
    (first : ∀ m, light m → received m)
    : (knows learner ∧ received learner) ∧ ¬ (∀ m, knows m → ¬ received m) := by
  have k := sufficiency _ endowment.1 endowment.2
  have d := first _ endowment.1
  exact ⟨⟨k,d⟩,fun all => all _ k d⟩

/-- ST I. 105.3, ad 3 The limit of an impressed species. -/
theorem an_impressed_created_likeness_can_actualize_an_intellect_without_being_a_medium_sufficient_to_see_the_divine_essence
    (Spec : Type)
    (image : Spec)
    (created adequate finiteMode vision impressed : Spec → Prop)
    (instanceFact : created image ∧ impressed image)
    (finite : ∀ f, created f → finiteMode f)
    (excess : ∀ f, finiteMode f → ¬ adequate f)
    (medium : ∀ f, vision f → adequate f)
    : (impressed image ∧ ¬ vision image) ∧ ¬ (∀ f, impressed f → vision f) := by
  have h := no_created_species_suffices_for_vision Spec created adequate finiteMode vision finite excess medium image instanceFact.1
  exact ⟨⟨instanceFact.2,h⟩,fun all => h (all _ instanceFact.2)⟩

end Aquinas.Prima
