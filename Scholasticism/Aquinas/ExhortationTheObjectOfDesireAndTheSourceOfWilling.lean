import Scholasticism.Aquinas.ACommonVisionAndTheTeachingOfParticularTruths

namespace Aquinas.Prima

/-- ST I. 106.2, arg. 1 What does purification remove?. -/
theorem purification_and_perfection_imply_a_change_in_will_only_if_the_defect_and_end_in_question_belong_to_will
    (Act : Type)
    (teaching : Act)
    (removesIgnorance removesFault purifies : Act → Prop)
    (lesson : removesIgnorance teaching)
    (innocence : ¬ removesFault teaching)
    (learning : ∀ x, removesIgnorance x → purifies x)
    : (purifies teaching ∧ ¬ removesFault teaching) ∧ ¬ (∀ x, purifies x → removesFault x) := by
  have p := learning _ lesson
  exact ⟨⟨p,innocence⟩,fun all => innocence (all _ p)⟩

/-- ST I. 106.2, arg. 2 The name of the seraphim. -/
theorem the_name_kindler_of_love_does_not_determine_whether_the_kindler_persuades_or_produces_the_power_to_love
    (Agent : Type)
    (seraph : Agent)
    (persuades kindles givesLovePower : Agent → Prop)
    (appeal : persuades seraph)
    (effect : ∀ a, persuades a → kindles a)
    (origin : ¬ givesLovePower seraph)
    : kindles seraph ∧ ¬ (∀ a, kindles a → givesLovePower a) := by
  have k := effect _ appeal
  exact ⟨k,fun all => origin (all _ k)⟩

/-- ST I. 106.2, arg. 3 A higher appetite and a lower appetite. -/
theorem the_subordination_of_two_appetites_in_one_soul_does_not_automatically_extend_to_the_wills_of_different_persons
    (Faculty Subject : Type)
    (high low : Faculty)
    (owner : Faculty → Subject)
    (outranks movesWithin : Faculty → Faculty → Prop)
    (rank : outranks high low)
    (two : owner high ≠ owner low)
    (within : ∀ a b, movesWithin a b → owner a = owner b)
    : (outranks high low ∧ ¬ movesWithin high low) ∧ ¬ (∀ a b, outranks a b → movesWithin a b) := by
  have n := fun h => two (within _ _ h)
  exact ⟨⟨rank,n⟩,fun all => n (all _ _ rank)⟩

/-- ST I. 106.2, s. c. Justification and rectitude. -/
theorem reserving_justification_to_god_excludes_angelic_interior_motion_given_the_stated_connection_with_rectitude_of_will
    (Agent : Type)
    (god angel : Agent)
    (movesWithin canJustify : Agent → Prop)
    (rectitude : ∀ a, movesWithin a → canJustify a)
    (gift : ∀ a, canJustify a → a = god)
    (creature : angel ≠ god)
    : ¬ canJustify angel ∧ ¬ movesWithin angel := by
  exact ⟨fun j => creature (gift _ j),fun m => creature (gift _ (rectitude _ m))⟩

/-- ST I. 106.2, co. Persuasion through the object. -/
theorem a_created_good_that_an_angel_can_present_may_attract_the_will_without_settling_every_desire_of_its_recipient
    (Object Need : Type)
    (offered supreme : Object)
    (unmet : Need)
    (attracts presented : Object → Prop)
    (meets : Object → Need → Prop)
    (appeal : attracts offered)
    (limit : ¬ meets offered unmet)
    (universal : ∀ n, meets supreme n)
    (message : presented offered)
    : (attracts offered ∧ ¬ (∀ n, meets offered n)) ∧ offered ≠ supreme ∧ presented offered := by
  have h := a_particular_good_can_attract_the_will_without_filling_the_whole_range_of_its_appetite Object Need offered supreme unmet attracts meets appeal limit universal
  exact ⟨h.1,h.2,message⟩

/-- ST I. 106.2, co. Movement on the side of the power. -/
theorem the_angel_who_proposes_a_created_good_does_not_thereby_confer_the_rational_appetite_or_change_its_intrinsic_inclination
    (Being : Type)
    (angel god : Being)
    (presents inward givesWill : Being → Prop)
    (persuasion : presents angel)
    (change : ∀ a, inward a → givesWill a)
    (source : ∀ a, givesWill a → a = god)
    (created : angel ≠ god)
    : (presents angel ∧ ¬ inward angel) ∧ ¬ (∀ a, presents a → inward a) := by
  have h := presenting_a_good_does_not_give_an_angel_interior_mastery_of_will Being angel god presents inward givesWill persuasion change source created
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- ST I. 106.2, ad 1 An analogy from sight. -/
theorem the_removal_of_darkness_the_presence_of_light_and_seeing_a_colour_distinguish_three_roles_in_one_intellectual_illumination
    (Episode : Type)
    (lesson : Episode)
    (cleared lit visibleColour perceived : Episode → Prop)
    (clearing : cleared lesson)
    (light : lit lesson)
    (object : visibleColour lesson)
    (vision : ∀ e, cleared e → lit e → visibleColour e → perceived e)
    : (cleared lesson ∧ lit lesson ∧ perceived lesson) ∧ (∃ e, visibleColour e ∧ perceived e) := by
  have p := vision _ clearing light object
  exact ⟨⟨clearing,light,p⟩,⟨lesson,object,p⟩⟩

/-- ST I. 106.2, ad 2 Kindling by persuasion. -/
theorem persuading_a_hearer_to_love_god_is_compatible_with_the_hearers_own_contribution_to_the_act
    (Case : Type)
    (accepted pending : Case)
    (presented assents loves : Case → Prop)
    (shown : presented accepted ∧ presented pending)
    (decisions : assents accepted ∧ ¬ assents pending)
    (persuasion : ∀ c, presented c → assents c → loves c)
    (own : ∀ c, loves c → assents c)
    : (loves accepted ∧ ¬ loves pending) ∧ ¬ (∀ c, presented c → loves c) := by
  have good := persuasion _ shown.1 decisions.1
  have no := fun l => decisions.2 (own _ l)
  exact ⟨⟨good,no⟩,fun all => no (all _ shown.2)⟩

/-- ST I. 106.2, ad 3 The domain of Aristotle’s comparison. -/
theorem a_sensory_appetite_operating_in_an_organ_and_two_angelic_wills_do_not_satisfy_the_same_conditions_of_subordination
    (Power Being : Type)
    (reason sense first second : Power)
    (owner : Power → Being)
    (organic : Power → Prop)
    (one : owner reason = owner sense)
    (body : organic sense)
    (angels : owner first ≠ owner second)
    (spiritual : ¬ organic second)
    : (owner reason = owner sense ∧ organic sense) ∧ ¬ (owner first = owner second ∧ organic second) ∧ ¬ organic second := by
  exact ⟨⟨one,body⟩,fun x => angels x.1,spiritual⟩

end Aquinas.Prima
