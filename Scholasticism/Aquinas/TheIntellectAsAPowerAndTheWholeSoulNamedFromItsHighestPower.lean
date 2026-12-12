import Scholasticism.Aquinas.ComparingPresentSensationRetainedImagesAndParticularIntentions

namespace Aquinas.Prima

/-- ST I. 79.1, arg. 1 Mind, spirit, lover and love. -/
theorem the_persistence_of_mind_without_body_and_the_dependence_of_love_on_a_lover_support_different_kinds_of_predication
    (Kind : Type)
    (apart loveRemoved : Kind)
    (mind body lover love : Kind → Prop)
    (separation : mind apart ∧ ¬ body apart)
    (noLover : ¬ lover loveRemoved)
    (relation : ∀ t, love t → lover t)
    : (mind apart ∧ ¬ body apart ∧ ¬ love loveRemoved) ∧ ¬ (∀ t, mind t → body t) := by
  exact ⟨⟨separation.1,separation.2,fun h => noLover (relation _ h)⟩,fun all => separation.2 (all _ separation.1)⟩

/-- ST I. 79.1, arg. 2 Understanding and willing in one mind. -/
theorem understanding_and_will_can_belong_to_one_mind_without_belonging_to_one_genus_by_object
    (Person Kind : Type)
    (understanding will : Person)
    (mind : Kind)
    (bearer obj : Person → Kind)
    (unity : bearer understanding = mind ∧ bearer will = mind)
    (aspects : obj understanding ≠ obj will)
    : (understanding ≠ will ∧ bearer understanding = bearer will) ∧ ¬ (∀ x y, bearer x = bearer y → obj x = obj y) := by
  have h := unity.1.trans unity.2.symm
  exact ⟨⟨fun e => aspects (congrArg obj e),h⟩,fun all => aspects (all _ _ h)⟩

/-- ST I. 79.1, arg. 3 Gregory’s reading of every creature. -/
theorem sharing_understanding_with_an_angel_does_not_make_every_human_operation_intellectual
    (Kind : Type)
    (human angel animal tree stone : Kind)
    (existsInOrder lives senses understands : Kind → Prop)
    (physical : existsInOrder human ∧ existsInOrder stone)
    (vital : lives human ∧ lives tree)
    (sensory : senses human ∧ senses animal)
    (intellectual : understands human ∧ understands angel)
    (contrast : ¬ senses angel)
    : (existsInOrder stone ∧ lives tree ∧ senses animal ∧ understands angel) ∧ (understands human ∧ senses human ∧ human ≠ angel) := by
  exact ⟨⟨physical.2,vital.2,sensory.2,intellectual.2⟩,⟨intellectual.1,sensory.1,fun e => contrast (e ▸ sensory.1)⟩⟩

/-- ST I. 79.1, arg. 4 From immateriality to intellectual capacity. -/
theorem essence_as_the_ground_of_immateriality_entails_a_ground_for_thought_without_identifying_essence_and_power
    (Kind : Type)
    (essence capacity : Kind)
    (immaterial intellectual : Kind → Prop)
    (grounds : Kind → Kind → Prop)
    (soul : immaterial essence)
    (source : ∀ x, immaterial x → grounds x capacity)
    (efficacy : ∀ x, grounds x capacity → intellectual capacity)
    (identification : ∀ x y, grounds x y → x = y)
    : (grounds essence capacity ∧ intellectual capacity) ∧ essence = capacity := by
  have h := source _ soul
  exact ⟨⟨h,efficacy _ h⟩,identification _ _ h⟩

/-- ST I. 79.1, s. c. The fifth family of capacity. -/
theorem the_aristotelian_list_includes_the_power_of_thinking_without_giving_it_to_every_living_subject
    (Kind : Type)
    (plant human : Kind)
    (vital understands : Kind → Prop)
    (growth : vital plant ∧ ¬ understands plant)
    (intellect : vital human ∧ understands human)
    : (plant ≠ human ∧ vital human ∧ understands human) ∧ ¬ (∀ x, vital x → understands x) := by
  exact ⟨⟨fun e => growth.2 (e ▸ intellect.2),intellect⟩,fun all => growth.2 (all _ growth.1)⟩

/-- ST I. 79.1, co. Applying the earlier distinction of acts. -/
theorem a_created_intellects_openness_to_truth_and_its_subjects_determined_existence_distinguish_the_intellect_from_essence
    (Person Kind : Type)
    (human essence faculty : Person)
    (being thinking properAct : Person → Kind)
    (openInScope : Kind → Prop)
    (truth : openInScope (thinking human))
    (species : ¬ openInScope (being human))
    (substantial : properAct essence = being human)
    (operation : properAct faculty = thinking human)
    : (thinking human ≠ being human ∧ essence ≠ faculty) ∧ ¬ (∀ x y, properAct x ≠ properAct y → x = y) := by
  have h := the_distinct_acts_of_existing_and_understanding_require_distinct_principles_when_each_power_has_its_proper_act Person Kind human essence faculty being thinking properAct openInScope truth species substantial operation
  exact ⟨⟨h.2,h.1.1⟩,fun all => h.1.1 (all _ _ h.1.2)⟩

/-- ST I. 79.1, ad 1 Naming the whole from its principal power. -/
theorem a_name_taken_from_the_principal_power_can_designate_the_whole_soul_without_identifying_its_two_referents
    (Person Kind : Type)
    (substance faculty : Person)
    (wholeUse operativeUse : Kind)
    (names : Kind → Person)
    (whole : names wholeUse = substance)
    (part : names operativeUse = faculty)
    (distinction : substance ≠ faculty)
    : (wholeUse ≠ operativeUse ∧ names wholeUse ≠ names operativeUse) ∧ ¬ (∀ x y, names x = names y) := by
  have d : names wholeUse ≠ names operativeUse := fun h => distinction (whole.symm.trans (h.trans part))
  exact ⟨⟨fun e => d (congrArg names e),d⟩,fun all => d (all _ _)⟩

/-- ST I. 79.1, ad 2 Why the will belongs to mind. -/
theorem appetite_can_follow_sense_and_intellect_in_different_modes_while_its_own_formal_object_remains_distinct
    (Kind : Type)
    (sense passion intellect will : Kind)
    (organic appetitive : Kind → Prop)
    (sensitive : organic sense ∧ organic passion)
    (higher : ¬ organic intellect ∧ ¬ organic will)
    (classification : appetitive passion ∧ appetitive will ∧ ¬ appetitive intellect)
    : (passion ≠ will ∧ intellect ≠ will) ∧ ¬ (∀ x, appetitive x → organic x) ∧ ¬ (∀ x, appetitive x → ¬ organic x) := by
  exact ⟨⟨fun e => higher.2 (e ▸ sensitive.2),fun e => classification.2.2 (e ▸ classification.2.1)⟩,fun all => higher.2 (all _ classification.2.1),fun all => all _ classification.1 sensitive.2⟩

/-- ST I. 79.1, ad 3 What distinguishes the angelic denomination. -/
theorem angelic_cognition_can_be_wholly_intellectual_even_when_the_human_who_shares_understanding_also_perceives
    (Person Kind : Type)
    (angel human : Person)
    (thought perception : Kind)
    (cognizes : Person → Kind → Prop)
    (intellectual : Kind → Prop)
    (nourishes : Person → Prop)
    (angelic : ∀ f, cognizes angel f → intellectual f)
    (humanActs : cognizes human thought ∧ intellectual thought ∧ cognizes human perception ∧ ¬ intellectual perception)
    (nutrition : nourishes human ∧ ¬ nourishes angel)
    : ((∃ f, cognizes human f ∧ ¬ intellectual f) ∧ ¬ (∃ f, cognizes angel f ∧ ¬ intellectual f)) ∧ (nourishes human ∧ human ≠ angel) := by
  have h := an_angel_can_be_denominated_mind_from_all_its_cognition_while_a_human_has_both_intellectual_and_sensory_cognition Person Kind angel human thought perception cognizes intellectual angelic humanActs
  exact ⟨⟨⟨perception,humanActs.2.2⟩,fun ⟨f,x,y⟩ => y (angelic _ x)⟩,⟨nutrition.1,Ne.symm h.2.2⟩⟩

/-- ST I. 79.1, ad 4 The source of the created capacity. -/
theorem grounding_an_intellectual_power_in_an_immaterial_essence_can_preserve_the_distinction_between_ground_and_power
    (Person Kind : Type)
    (intellect essence : Person)
    (thinking existing : Kind)
    (properAct : Person → Kind)
    (grounds : Person → Person → Prop)
    (faculty : properAct intellect = thinking)
    (subject : properAct essence = existing)
    (different : thinking ≠ existing)
    (dependence : grounds essence intellect)
    : (grounds essence intellect ∧ essence ≠ intellect) ∧ ¬ (∀ x y, grounds x y → x = y) := by
  have h := the_created_intellectual_power_differs_from_essence Person Kind intellect essence thinking existing properAct faculty subject different
  exact ⟨⟨dependence,Ne.symm h⟩,fun all => h (all _ _ dependence).symm⟩

end Aquinas.Prima
