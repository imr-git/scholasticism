import Scholasticism.Lombard.AngelicGraceAndPowerArguments
import Scholasticism.Aquinas.AbrahamLazarusAndTheDifferentKnowledgeOfPeersAndAngels

namespace Aquinas.Prima

/-- ST I. 89.3, arg. 1 Knowing someone who knows natural objects. -/
theorem knowing_a_spirit_and_its_possession_of_a_representation_does_not_confer_its_entire_representational_content
    (Spirit Item : Type)
    (angel : Spirit)
    (oak : Item)
    (knowsSpirit : Spirit → Prop)
    (represented : Spirit → Item → Prop)
    (knowsNature : Item → Prop)
    (first : knowsSpirit angel)
    (content : represented angel oak)
    (limitCase : ¬ knowsNature oak)
    : (∃ s x, knowsSpirit s ∧ represented s x ∧ ¬ knowsNature x) ∧ ¬ (∀ s x, knowsSpirit s → represented s x → knowsNature x) := by
  exact ⟨⟨angel,oak,first,content,limitCase⟩,fun law => limitCase (law _ _ first content)⟩

/-- ST I. 89.3, arg. 2 A shift in the degree of knowledge. -/
theorem grasping_a_nobler_object_in_a_confused_way_cannot_establish_distinct_knowledge_of_every_lesser_object
    (Object : Type)
    (angel plant : Object)
    (rank : Object → Nat)
    (broadly clearly : Object → Prop)
    (higher : rank plant < rank angel)
    (initial : broadly angel)
    (lacking : ¬ clearly plant)
    : (broadly angel ∧ ¬ clearly plant) ∧ ¬ (∀ x y, rank y < rank x → broadly x → clearly y) := by
  exact ⟨⟨initial,lacking⟩,fun law => lacking (law _ _ higher initial)⟩

/-- ST I. 89.3, s. c. 1 The range of Isidore’s claim. -/
theorem learning_during_a_long_life_excludes_prior_omniscience_in_the_domain_to_which_the_learned_fact_belongs
    (Spirit Fact : Type)
    (demon : Spirit)
    (event : Fact)
    (experienced laterKnows : Spirit → Fact → Prop)
    (goodWill : Spirit → Prop)
    (priorKnows inDomain : Fact → Prop)
    (occasion : experienced demon event)
    (learning : ∀ s f, experienced s f → laterKnows s f)
    (lostWill : ¬ goodWill demon)
    (prior : ¬ priorKnows event)
    : laterKnows demon event ∧ (inDomain event → ¬ (∀ e, inDomain e → priorKnows e)) := by
  have changed := Lombard.empirical_knowledge_can_survive_the_loss_of_a_good_will demon event experienced laterKnows goodWill occasion learning lostWill
  exact ⟨changed.1,fun atIssue law => prior (law _ atIssue)⟩

/-- ST I. 89.3, s. c. 2 The value of learning during life. -/
theorem the_objection_from_wasted_study_requires_the_same_kind_of_knowledge_to_be_available_without_study
    (Question : Type)
    (difference : Question)
    (general studied yields : Question → Prop)
    (futile : Prop)
    (caseStudy : studied difference ∧ ¬ general difference)
    (benefit : ∀ x, studied x → ¬ general x → yields x)
    (idle : futile → (∀ x, ¬ yields x))
    : (∃ x, studied x ∧ ¬ general x ∧ yields x) ∧ ¬ futile := by
  have h := benefit _ caseStudy.1 caseStudy.2
  exact ⟨⟨difference,caseStudy.1,caseStudy.2,h⟩,fun no => idle no _ h⟩

/-- ST I. 89.3, co. Universal scope and specific precision. -/
theorem all_natural_kinds_can_fall_under_general_knowledge_without_all_their_specific_differences_being_known
    (Object : Type)
    (natural represented inGeneral distinctly : Object → Prop)
    (oak : Object)
    (range : ∀ x, natural x → represented x)
    (uptake : ∀ x, represented x → inGeneral x)
    (instanceCase : natural oak)
    (limitCase : ¬ distinctly oak)
    : (∀ x, natural x → inGeneral x) ∧ ¬ (∀ x, natural x → distinctly x) ∧ (∃ x, natural x ∧ inGeneral x ∧ ¬ distinctly x) := by
  have r := general_knowledge_of_natures_can_lack_specific_distinctness Object natural represented inGeneral distinctly oak range uptake instanceCase limitCase
  obtain ⟨x,isNatural,unknown⟩ := r.2
  exact ⟨r.1,fun law => unknown (law _ isNatural),⟨x,isNatural,r.1 _ isNatural,unknown⟩⟩

/-- ST I. 89.3, co. Augustine’s ordering of the firmament. -/
theorem augustines_firmament_is_made_known_to_the_intellectual_creature_in_an_order_distinct_from_its_own_creation
    (Item : Type)
    (light firmament : Item)
    (known created : Item → Nat)
    (lightCase : known light = created light)
    (workCase : known firmament < created firmament)
    : light ≠ firmament ∧ known firmament < created firmament ∧ ¬ (∀ x, known x < created x) := by
  have old := augustines_intellectual_light_knows_its_own_formation_in_being_formed_while_receiving_knowledge_of_lower_works_in_a_prior_order Item light firmament known created lightCase workCase
  exact ⟨old.1,workCase,old.2.1⟩

/-- ST I. 89.3, ad 1 The medium of the angel’s knowledge. -/
theorem knowing_an_angel_by_a_likeness_need_not_reproduce_the_species_by_which_the_angel_knows_a_natural_thing
    (Knower : Type)
    (first second : Knower)
    (knowsAngel hasSpecies knowsBySpecies : Knower → Prop)
    (common : knowsAngel first ∧ knowsAngel second)
    (unequal : hasSpecies first ∧ ¬ hasSpecies second)
    (means : ∀ k, knowsBySpecies k ↔ hasSpecies k)
    : (knowsBySpecies first ∧ ¬ knowsBySpecies second) ∧ ¬ (∀ k, knowsAngel k → knowsBySpecies k) := by
  have no := fun h => unequal.2 ((means _).mp h)
  exact ⟨⟨(means _).mpr unequal.1,no⟩,fun all => no (all _ common.2)⟩

/-- ST I. 89.3, ad 2 Keeping the degree fixed. -/
theorem the_same_qualification_can_apply_to_both_the_more_intelligible_object_and_the_natural_object
    (Object : Type)
    (angel plant : Object)
    (general clear : Object → Prop)
    (angelic : general angel ∧ ¬ clear angel)
    (natural : general plant ∧ ¬ clear plant)
    : (general angel ∧ general plant) ∧ ¬ (general angel → clear plant) ∧ ¬ (∀ x, general x → clear x) := by
  exact ⟨⟨angelic.1,natural.1⟩,fun rule => natural.2 (rule angelic.1),fun rule => angelic.2 (rule _ angelic.1)⟩

/-- ST I. 89.3, ad 3 Isidore says foreknowledge. -/
theorem knowledge_of_present_natures_and_knowledge_of_contingent_events_requiring_a_cause_or_a_disclosure_have_different_domains
    (Event : Type)
    (future : Event)
    (known byCause disclosed : Event → Prop)
    (alternatives : ∀ e, known e → byCause e ∨ disclosed e)
    (contingent : ¬ byCause future)
    (noRevelation : ¬ disclosed future)
    : ¬ known future ∧ ¬ (∀ e, known e) := by
  have h := fun k => (alternatives _ k).elim contingent noRevelation
  exact ⟨h,fun all => h (all _)⟩

/-- ST I. 89.3, ad 4 Why study retains its purpose. -/
theorem a_distinction_learned_by_study_can_be_a_real_increment_even_if_a_general_answer_is_already_available
    (Object Mark : Type)
    (first second : Object)
    (general studied : Object → Mark)
    (broad : general first = general second)
    (detail : studied first ≠ studied second)
    : first ≠ second ∧ ¬ (∃ f : Mark → Mark, ∀ x, f (general x) = studied x) := by
  refine ⟨fun eq => detail (congrArg studied eq),?_⟩
  rintro ⟨f,h⟩
  exact detail ((h _).symm.trans ((congrArg f broad).trans (h _)))

end Aquinas.Prima
