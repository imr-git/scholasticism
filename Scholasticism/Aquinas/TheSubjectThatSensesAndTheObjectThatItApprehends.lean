import Scholasticism.Aquinas.ThreeOrdersOfPriorityAmongThePowersOfTheSoul

namespace Aquinas.Prima

/-- ST I. 77.5, arg. 1 The force of a possessive phrase. -/
theorem extending_the_subject_relation_of_bodily_powers_to_every_power_named_from_the_soul_would_put_each_in_the_soul_alone
    (Person Kind : Type)
    (soul body : Person)
    (muscular sensory : Kind)
    (belongs borne : Kind → Person → Prop)
    (bodily : belongs muscular body ∧ borne muscular body)
    (psychic : belongs sensory soul)
    (transfers : ∀ f s, belongs f s → borne f s)
    : borne sensory soul ∧ (∃ f, belongs f body ∧ borne f body) := by
  exact ⟨transfers _ _ psychic,⟨muscular,bodily⟩⟩

/-- ST I. 77.5, arg. 2 What is first in the power to act. -/
theorem attributing_sensation_to_the_body_through_the_soul_gives_a_subject_only_if_priority_of_source_is_priority_of_inherence
    (Person Kind : Type)
    (soul body : Person)
    (vision : Kind)
    (explains : Person → Person → Kind → Prop)
    (primarySubject : Person → Kind → Prop)
    (animation : explains soul body vision)
    (movesSubject : ∀ x y f, explains x y f → primarySubject x f)
    : primarySubject soul vision ∧ (∃ y, explains soul y vision) := by
  exact ⟨movesSubject _ _ _ animation,⟨body,animation⟩⟩

/-- ST I. 77.5, arg. 3 Fear and the phrase without the body. -/
theorem an_affection_apprehended_without_a_present_external_body_would_entail_disembodied_sensing_only_under_a_further_rule
    (Kind : Type)
    (fear : Kind)
    (perceived external assisted : Kind → Prop)
    (soulAlone : Prop)
    (report : perceived fear ∧ ¬ external fear)
    (bridge : ∀ e, perceived e → ¬ external e → ¬ assisted e)
    (consequence : (∃ e, perceived e ∧ ¬ assisted e) → soulAlone)
    : (perceived fear ∧ ¬ assisted fear) ∧ soulAlone := by
  have h := bridge _ report.1 report.2
  exact ⟨⟨report.1,h⟩,consequence ⟨fear,report.1,h⟩⟩

/-- ST I. 77.5, arg. 3 Augustine’s own example of fear. -/
theorem augustines_example_of_fear_allows_a_bodily_sign_with_an_origin_in_the_soul
    (Kind : Type)
    (fright bodilyCause : Kind)
    (trembles fromSoul fromBody : Kind → Prop)
    (fear : trembles fright ∧ fromSoul fright ∧ ¬ fromBody fright)
    (other : trembles bodilyCause ∧ fromBody bodilyCause)
    : (trembles fright ∧ fromSoul fright) ∧ fright ≠ bodilyCause ∧ ¬ (∀ e, trembles e → fromBody e) := by
  exact ⟨⟨fear.1,fear.2.1⟩,fun e => fear.2.2 (e ▸ other.2),fun all => fear.2.2 (all _ fear.1)⟩

/-- ST I. 77.5, s. c. Why the act and its power must have a bearer. -/
theorem aristotles_assignment_of_sensation_to_the_living_whole_precludes_ascribing_every_sensory_power_to_the_soul_alone
    (Person Kind : Type)
    (compound soul : Person)
    (vision : Kind)
    (inWhich : Kind → Person)
    (perceiver : Person)
    (sensory : Kind → Prop)
    (subject : perceiver = compound)
    (powerFollows : inWhich vision = perceiver)
    (caseSight : sensory vision)
    (difference : compound ≠ soul)
    : (inWhich vision = compound ∧ inWhich vision ≠ soul) ∧ ¬ (∀ p, sensory p → inWhich p = soul) := by
  have h := powerFollows.trans subject
  have n := fun k => difference (h.symm.trans k)
  exact ⟨⟨h,n⟩,fun all => n (all _ caseSight)⟩

/-- ST I. 77.5, co. The subject of each operation. -/
theorem following_the_subjects_of_sight_and_understanding_assigns_their_powers_to_different_bearers
    (Person Kind : Type)
    (sight intellect seeing thinking : Kind)
    (compound soul : Person)
    (actOf : Kind → Kind)
    (bearerOfAct bearerOfPower : Kind → Person)
    (relation : ∀ f, bearerOfPower f = bearerOfAct (actOf f))
    (actualSight : actOf sight = seeing)
    (actualThought : actOf intellect = thinking)
    (perceived : bearerOfAct seeing = compound)
    (thought : bearerOfAct thinking = soul)
    (distinct : compound ≠ soul)
    : (bearerOfPower sight = compound ∧ bearerOfPower intellect = soul) ∧ ¬ (∀ f, bearerOfPower f = soul) ∧ ¬ (∀ f, bearerOfPower f = compound) := by
  have h := the_subject_of_a_power_follows_the_subject_of_its_operation Kind Kind Person sight intellect seeing thinking compound soul actOf bearerOfAct bearerOfPower relation actualSight actualThought perceived thought
  exact ⟨h,fun all => distinct (h.1.symm.trans (all sight)),fun all => distinct ((all intellect).symm.trans h.2)⟩

/-- ST I. 77.5, ad 1 One source for powers with more than one subject. -/
theorem all_powers_can_originate_in_the_soul_while_one_belongs_to_the_composite_as_its_subject
    (Person Kind : Type)
    (soul composite : Person)
    (vision : Kind)
    (fromSource : Kind → Person → Prop)
    (subject : Kind → Person)
    (source : ∀ p, fromSource p soul)
    (sensory : subject vision = composite)
    (distinct : composite ≠ soul)
    : (fromSource vision soul ∧ subject vision = composite) ∧ ¬ (∀ p s, fromSource p s → subject p = s) := by
  exact ⟨⟨source _,sensory⟩,fun all => distinct (sensory.symm.trans (all _ _ (source _)))⟩

/-- ST I. 77.5, ad 2 The body sees through the soul. -/
theorem the_priority_of_the_soul_in_explaining_organic_sight_does_not_transfer_that_exercise_from_its_living_subject
    (Person Kind : Type)
    (soul composite : Person)
    (seeing : Kind)
    (source subject : Kind → Person)
    (form : source seeing = soul)
    (organ : subject seeing = composite)
    (distinct : soul ≠ composite)
    : source seeing ≠ subject seeing ∧ ¬ (∀ e, source e = subject e) := by
  have d := fun h : source seeing = subject seeing => distinct (form.symm.trans (h.trans organ))
  exact ⟨d,fun all => d (all _)⟩

/-- ST I. 77.5, ad 3 Aquinas’s distinction between exercise and object. -/
theorem a_wound_and_a_sadness_apprehended_on_hearing_news_can_differ_as_objects_while_both_episodes_use_a_bodily_power
    (Kind : Type)
    (wound sorrow : Kind)
    (organic objectInBody : Kind → Prop)
    (wounded : organic wound ∧ objectInBody wound)
    (news : organic sorrow ∧ ¬ objectInBody sorrow)
    : (organic wound ∧ organic sorrow ∧ wound ≠ sorrow) ∧ ¬ (∀ e, organic e → objectInBody e) := by
  exact ⟨⟨wounded.1,news.1,fun e => news.2 (e ▸ wounded.2)⟩,fun all => news.2 (all _ news.1)⟩

/-- ST I. 77.5, ad 3 Two accounts of Augustine’s usage. -/
theorem an_absent_neighbour_imagined_and_the_love_grasped_in_a_command_exhibit_two_kinds_of_object_beyond_present_visual_stimuli
    (Kind : Type)
    (letters neighbor love : Kind)
    (presentToEye pictured understood : Kind → Prop)
    (reading : presentToEye letters)
    (imagined : ¬ presentToEye neighbor ∧ pictured neighbor)
    (charitable : understood love ∧ ¬ pictured love)
    : (letters ≠ neighbor ∧ neighbor ≠ love) ∧ ¬ (∀ x, understood x → pictured x) ∧ (∃ x, pictured x ∧ ¬ presentToEye x) := by
  have h := the_letters_the_imagined_neighbour_and_the_love_grasped_in_one_command_are_three_distinct_objects_of_attention Kind letters neighbor love presentToEye pictured understood reading imagined charitable
  exact ⟨h.1,h.2.1,⟨neighbor,imagined.2,imagined.1⟩⟩

end Aquinas.Prima
