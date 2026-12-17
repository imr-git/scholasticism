import Scholasticism.Aquinas.TheCommonExemplarAndTheRevealedProcessions

namespace Aquinas.Prima

/-- ST I. 93.6, arg. 1 The subject of Paul’s predicate. -/
theorem predicating_the_image_of_the_whole_man_does_not_imply_that_every_part_of_him_exhibits_the_relevant_likeness
    (Thing : Type)
    (human mind limb : Thing)
    (partOf : Thing → Thing → Prop)
    (named represents : Thing → Prop)
    (whole : named human)
    (mental : partOf mind human ∧ represents mind)
    (bodily : partOf limb human ∧ ¬ represents limb)
    : (∃ p, partOf p human ∧ represents p) ∧ ¬ (∀ w p, named w → partOf p w → represents p) := by
  exact ⟨⟨mind,mental⟩,fun all => bodily.2 (all _ _ whole bodily.1)⟩

/-- ST I. 93.6, arg. 2 How Genesis describes the recipients. -/
theorem a_distinction_in_body_can_be_present_in_two_persons_who_share_the_same_ground_for_bearing_the_image
    (Person Sex : Type)
    (first second : Person)
    (sex : Person → Sex)
    (mind image : Person → Prop)
    (difference : sex first ≠ sex second)
    (common : mind first ∧ mind second)
    (rule : ∀ x, mind x → image x)
    : (image first ∧ image second) ∧ ¬ (∀ x y, image x → image y → sex x = sex y) := by
  have f := rule _ common.1
  have s := rule _ common.2
  exact ⟨⟨f,s⟩,fun all => difference (all _ _ f s)⟩

/-- ST I. 93.6, arg. 3 The ground of a portrait. -/
theorem the_need_for_a_figure_in_a_bodily_portrait_cannot_be_extended_to_every_likeness_of_intellectual_operation
    (Thing : Type)
    (portrait mind : Thing)
    (image bodilyShape intellectualAct : Thing → Prop)
    (visible : image portrait ∧ bodilyShape portrait)
    (inward : intellectualAct mind ∧ ¬ bodilyShape mind)
    (likeness : ∀ x, intellectualAct x → image x)
    : (image portrait ∧ image mind) ∧ ¬ (∀ x, image x → bodilyShape x) := by
  have im := likeness _ inward.1
  exact ⟨⟨visible.1,im⟩,fun every => inward.2 (every _ im)⟩

/-- ST I. 93.6, arg. 4 Three kinds of vision. -/
theorem a_threefold_structure_in_each_mode_of_vision_leaves_open_which_of_the_three_has_the_origin_needed_for_the_image
    (Mode : Type)
    (sensible intellectual : Mode)
    (count : Mode → Nat)
    (rightOrigin : Mode → Prop)
    (triads : count sensible = 3 ∧ count intellectual = 3)
    (contrast : ¬ rightOrigin sensible ∧ rightOrigin intellectual)
    : count sensible = count intellectual ∧ ¬ (∀ x y, count x = count y → (rightOrigin x ↔ rightOrigin y)) := by
  have eq := triads.1.trans triads.2.symm
  exact ⟨eq,fun all => contrast.1 ((all _ _ eq).mpr contrast.2)⟩

/-- ST I. 93.6, s. c. The new human in Ephesians and Colossians. -/
theorem the_two_pauline_descriptions_of_renewal_connect_knowledge_after_the_creators_image_to_the_spirit_of_the_mind
    (Part : Type)
    (mental : Part)
    (renewed renewedInKnowledge bearsRenewedImage : Part → Prop)
    (ephesians : ∀ p, renewed p → p = mental)
    (colossians : ∀ p, bearsRenewedImage p → renewedInKnowledge p)
    (event : ∀ p, renewedInKnowledge p → renewed p)
    (renewalCase : bearsRenewedImage mental)
    : (∀ p, bearsRenewedImage p → p = mental) ∧ (renewedInKnowledge mental ∧ renewed mental) := by
  have h := colossians _ renewalCase
  exact ⟨fun p r => ephesians _ (event _ (colossians _ r)),h,event _ h⟩

/-- ST I. 93.6, co. Traces, images and the case of ashes. -/
theorem ashes_can_indicate_the_fire_that_produced_them_without_having_the_fire_elements_own_form
    (Thing : Type)
    (ashes mind : Thing)
    (ordered trace image intellectual : Thing → Prop)
    (effect : ordered ashes)
    (history : ∀ x, ordered x → trace x)
    (lack : ¬ intellectual ashes)
    (limit : ∀ x, image x → intellectual x)
    (mentality : image mind)
    : (trace ashes ∧ ¬ image ashes) ∧ image mind ∧ ¬ (∀ x, trace x → image x) := by
  have h := a_trace_of_divine_art_can_fall_short_of_the_image Thing ashes mind ordered trace image intellectual effect history lack limit mentality
  exact ⟨⟨h.1,h.2.1⟩,h.2.2,fun all => h.2.1 (all _ h.1)⟩

/-- ST I. 93.6, co. The building as a trace. -/
theorem the_plan_and_use_of_a_house_can_show_intelligence_and_intention_in_its_maker_without_endowing_the_house_with_either
    (Being : Type)
    (house maker : Being)
    (followsPlan servesEnd : Being → Prop)
    (conceives intends : Being → Prop)
    (formedBy : Being → Being → Prop)
    (work : formedBy house maker ∧ followsPlan house ∧ servesEnd house)
    (art : ∀ x a, formedBy x a → followsPlan x → conceives a)
    (useRule : ∀ x a, formedBy x a → servesEnd x → intends a)
    (artifact : ¬ conceives house ∧ ¬ intends house)
    : (conceives maker ∧ intends maker) ∧ maker ≠ house ∧ ¬ (∀ x, followsPlan x → conceives x) := by
  have c := art _ _ work.1 work.2.1
  exact ⟨⟨c,useRule _ _ work.1 work.2.2⟩,fun eq => artifact.1 (eq ▸ c),fun rule => artifact.1 (rule _ work.2.1)⟩

/-- ST I. 93.6, ad 1 The denarius and the impressed image. -/
theorem naming_a_coin_caesars_image_depends_on_the_mark_it_bears_just_as_naming_a_person_an_image_depends_on_the_mind
    (Thing : Type)
    (coin mark caesar blank : Thing)
    (contains depicts called : Thing → Thing → Prop)
    (grounds : Thing → Thing → Thing → Prop)
    (impression : contains coin mark)
    (ruler : depicts mark caesar)
    (different : coin ≠ mark)
    (nameRule : ∀ x y z, contains x y → depicts y z → called x z)
    (groundRule : ∀ x y z, contains x y → depicts y z → grounds y x z)
    (need : ∀ x z, called x z → (∃ y, contains x y ∧ depicts y z))
    (emptyCase : ¬ (∃ y, contains blank y ∧ depicts y caesar))
    : (called coin caesar ∧ grounds mark coin caesar) ∧ ¬ called blank caesar ∧ coin ≠ blank := by
  have h := Lombard.the_image_name_can_reach_a_panel_or_a_coin_while_its_representation_of_the_original_still_depends_on_what_it_bears coin mark caesar contains depicts called grounds impression ruler different nameRule groundRule need
  have no := h.2.2 blank emptyCase
  exact ⟨h.1,no,fun e => no (e ▸ h.1.1)⟩

/-- ST I. 93.6, ad 2 The mother in the proposed triad. -/
theorem the_mothers_role_in_generation_prevents_a_family_of_three_from_reproducing_the_personal_origins_as_proposed
    (Family Divine : Type)
    (mother child : Family)
    (spirit son : Divine)
    (role : Family → Divine)
    (familyOrigin : Family → Family → Prop)
    (divineOrigin : Divine → Divine → Prop)
    (assignment : role mother = spirit ∧ role child = son)
    (parent : familyOrigin mother child)
    (exclusion : ¬ divineOrigin spirit son)
    : ¬ (∀ a b, familyOrigin a b → divineOrigin (role a) (role b)) := by
  intro matchAll
  have h := matchAll _ _ parent
  rw [assignment.1,assignment.2] at h
  exact exclusion h

/-- ST I. 93.6, ad 2 The individual and the time of the pronouncement. -/
theorem the_prior_image_in_one_human_and_the_absence_of_a_child_exclude_an_image_that_needs_three_family_members
    (Person Time : Type)
    (adam child : Person)
    (earlier : Time)
    (completeImage present : Person → Time → Prop)
    (genesis : completeImage adam earlier)
    (narrative : ¬ present child earlier)
    : (∃ t, completeImage adam t ∧ ¬ present child t) ∧ ¬ (∀ p t, completeImage p t → present child t) := by
  exact ⟨⟨earlier,genesis,narrative⟩,fun all => narrative (all _ _ genesis)⟩

/-- ST I. 93.6, ad 2 The two Pauline passages in Augustine. -/
theorem renewal_of_women_under_the_same_image_is_compatible_with_the_persistence_of_bodily_difference_after_baptism
    (Person Sex : Type)
    (man woman : Person)
    (sex : Person → Sex)
    (baptized renewed image : Person → Prop)
    (baptism : baptized man ∧ baptized woman)
    (renewal : ∀ x, baptized x → renewed x)
    (newLife : ∀ x, renewed x → image x)
    (bodily : sex man ≠ sex woman)
    : (image man ∧ image woman) ∧ ¬ (∀ x y, renewed x → renewed y → sex x = sex y) := by
  have m := renewal _ baptism.1
  have w := renewal _ baptism.2
  exact ⟨⟨newLife _ m,newLife _ w⟩,fun rule => bodily (rule _ _ m w)⟩

/-- ST I. 93.6, ad 3 The sign in bodily posture. -/
theorem the_upright_stance_can_point_to_the_minds_contemplation_of_higher_things_without_taking_its_place_as_the_image
    (Subject : Type)
    (person mind posture original : Subject)
    (contains represents namedImage indicates : Subject → Subject → Prop)
    (inside : contains person mind)
    (likeness : represents mind original)
    (distinct : person ≠ mind)
    (denomination : ∀ x y z, contains x y → represents y z → namedImage x z)
    (sign : indicates posture mind)
    (limit : ¬ represents posture original)
    : (indicates posture mind ∧ posture ≠ mind) ∧ namedImage person original ∧ ¬ represents posture original := by
  have h := Lombard.the_upright_body_can_indicate_the_rational_images_orientation_without_being_the_ground_of_the_divine_image person mind posture original contains represents namedImage indicates inside likeness distinct denomination sign limit
  obtain ⟨_,_,_,named⟩ := h.1
  exact ⟨h.2.1,named,limit⟩

/-- ST I. 93.6, ad 4 Testing the two sensory triads. -/
theorem three_differences_of_origin_separate_sensible_and_imaginative_vision_from_the_trinitarian_image
    (Mode : Type)
    (bodily imaginary : Mode)
    (sharesNature soleSource jointOrigin image : Mode → Prop)
    (sources : ¬ sharesNature bodily ∧ ¬ sharesNature imaginary)
    (faculties : ¬ soleSource bodily ∧ ¬ soleSource imaginary)
    (attention : ¬ jointOrigin bodily ∧ ¬ jointOrigin imaginary)
    (criterion : ∀ x, image x → sharesNature x ∧ soleSource x ∧ jointOrigin x)
    : (¬ image bodily ∧ ¬ image imaginary) ∧ (∀ x, image x → soleSource x) ∧ (∀ x, image x → jointOrigin x) ∧ (¬ soleSource bodily ∧ ¬ jointOrigin imaginary) := by
  exact ⟨⟨fun i => sources.1 ((criterion _ i).1),fun i => sources.2 ((criterion _ i).1)⟩,fun x i => (criterion _ i).2.1,fun x i => (criterion _ i).2.2,faculties.1,attention.2⟩

end Aquinas.Prima
