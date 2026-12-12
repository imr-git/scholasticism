import Scholasticism.Aquinas.DelegatedGovernmentAndTheTwoEndsOfASingleDisclosure

namespace Aquinas.Prima

/-- ST I. 110.1, arg. 1 A fixed mode of acting. -/
theorem a_body_with_a_fixed_mode_of_acting_may_still_require_an_external_cause_to_exercise_its_power
    (Stage : Type)
    (rest motion : Stage)
    (fixed moved acts : Stage → Prop)
    (determinate : fixed rest ∧ fixed motion)
    (restCase : ¬ moved rest)
    (exercise : acts motion)
    (condition : ∀ t, acts t → moved t)
    : (fixed rest ∧ ¬ acts rest) ∧ (fixed motion ∧ acts motion) ∧ rest ≠ motion := by
  have n := fun h => restCase (condition _ h)
  exact ⟨⟨determinate.1,n⟩,⟨determinate.2,exercise⟩,fun e => n (e ▸ exercise)⟩

/-- ST I. 110.1, arg. 2 The unproved exclusivity of bodily causes. -/
theorem an_intermediate_bodily_governor_excludes_a_spiritual_governor_only_if_higher_government_cannot_reach_through_it
    (Being : Type)
    (spirit heaven lower : Being)
    (directs : Being → Being → Prop)
    (celestial : directs heaven lower)
    (superior : directs spirit heaven)
    (different : spirit ≠ heaven)
    (transmission : ∀ a b c, directs a b → directs b c → directs a c)
    : (directs spirit lower ∧ directs heaven lower) ∧ ¬ (∀ x y, directs x lower → directs y lower → x = y) := by
  have g := transmission _ _ _ superior celestial
  exact ⟨⟨g,celestial⟩,fun f => different (f _ _ g celestial)⟩

/-- ST I. 110.1, arg. 3 How finely should an office be counted?. -/
theorem two_species_can_share_the_same_general_office_so_counting_the_species_need_not_count_the_orders
    (Species Office : Type)
    (plant animal : Species)
    (generalOffice : Species → Office)
    (species : plant ≠ animal)
    (assigned : generalOffice plant = generalOffice animal)
    : (∃ a b, a ≠ b ∧ generalOffice a = generalOffice b) ∧ ¬ (∀ a b, generalOffice a = generalOffice b → a = b) := by
  exact the_number_of_subordinate_ranks_does_not_determine_the_number_of_the_arrangements_that_contain_them Species Office plant animal generalOffice species assigned

/-- ST I. 110.1, s. c. Augustine’s two links. -/
theorem augustines_subordination_of_irrational_to_rational_life_supplies_the_step_between_body_and_rational_government
    (Being : Type)
    (body alive rational : Being → Prop)
    (directs : Being → Being → Prop)
    (life : ∀ x, body x → (∃ y, alive y ∧ directs y x))
    (rationalOver : ∀ y, alive y → ¬ rational y → (∃ z, rational z ∧ directs z y))
    (transmission : ∀ a b c, directs a b → directs b c → directs a c)
    : ∀ x, body x → (∃ z, rational z ∧ directs z x) := by
  intro x bx
  obtain ⟨y,live,order⟩ := life _ bx
  by_cases h : rational y
  · exact ⟨y,h,order⟩
  · obtain ⟨z,rz,zy⟩ := rationalOver _ live h
    exact ⟨z,rz,transmission _ _ _ zy order⟩

/-- ST I. 110.1, s. c. What the mason’s work establishes. -/
theorem the_builders_moving_visible_stones_through_an_invisible_soul_does_not_make_the_soul_an_angel
    (Agent Work : Type)
    (soul : Agent)
    (building : Work)
    (invisible angel : Agent → Prop)
    (enables : Agent → Work → Prop)
    (human : invisible soul ∧ ¬ angel soul)
    (masonry : enables soul building)
    : (∃ a, invisible a ∧ enables a building) ∧ ¬ (∀ a, invisible a → enables a building → angel a) := by
  exact ⟨⟨soul,human.1,masonry⟩,fun f => human.2 (f _ human.1 masonry)⟩

/-- ST I. 110.1, co. The bailiff and the king. -/
theorem the_particular_bodily_power_falls_under_a_wider_intellectual_power_on_the_stated_rule_of_government
    (Power : Type)
    (body spirit : Power)
    (tied active : Power → Prop)
    (wider directs : Power → Power → Prop)
    (here : tied body)
    (universality : ∀ x, tied x → wider spirit x)
    (orderLaw : ∀ a b, wider a b → directs a b)
    (asymmetry : ∀ x, ¬ wider x x)
    (proper : active body)
    : (directs spirit body ∧ active body) ∧ spirit ≠ body := by
  have h := particular_bodily_powers_fall_under_a_more_universal_order Power body spirit wider directs tied here universality orderLaw
  exact ⟨⟨h,proper⟩,fun e => asymmetry _ (e ▸ universality _ here)⟩

/-- ST I. 110.1, ad 1 From disposition to exercise. -/
theorem determination_of_the_bodys_manner_of_action_leaves_the_initiation_of_its_exercise_to_be_accounted_for
    (Act : Type)
    (exercise : Act)
    (fixed enacted moved : Act → Prop)
    (hasSpiritualSource : Act → Prop)
    (caseGiven : fixed exercise ∧ enacted exercise)
    (motion : ∀ x, enacted x → moved x)
    (higher : ∀ x, moved x → hasSpiritualSource x)
    : (fixed exercise ∧ moved exercise ∧ hasSpiritualSource exercise) ∧ ¬ (∀ x, fixed x → ¬ moved x) := by
  have m := motion _ caseGiven.2
  exact ⟨⟨caseGiven.1,m,higher _ m⟩,fun f => f _ caseGiven.1 m⟩

/-- ST I. 110.1, ad 2 The event which celestial motion cannot explain. -/
theorem a_lower_event_outside_the_adequacy_of_celestial_motions_requires_an_additional_cause_on_the_proposed_exhaustion_of_causes
    (Event : Type)
    (extraordinary : Event)
    (occurs lower naturalMotion immediate : Event → Prop)
    (witness : occurs extraordinary ∧ lower extraordinary)
    (exceeds : ¬ naturalMotion extraordinary)
    (alternatives : ∀ e, occurs e → lower e → naturalMotion e ∨ immediate e)
    : (immediate extraordinary ∧ ¬ naturalMotion extraordinary) ∧ ¬ (∀ e, occurs e → lower e → naturalMotion e) := by
  have h := (alternatives _ witness.1 witness.2).resolve_left exceeds
  exact ⟨⟨h,exceeds⟩,fun f => exceeds (f _ witness.1 witness.2)⟩

/-- ST I. 110.1, ad 3 Three philosophical accounts. -/
theorem distinct_immaterial_exemplars_and_one_agent_intellect_assign_different_numbers_of_immediate_governors_to_the_same_two_kinds
    (Body Agent : Type)
    (animal plant : Body)
    (animalModel plantModel intellect : Agent)
    (platonic avicennian aristotelian : Agent → Body → Prop)
    (models : platonic animalModel animal ∧ platonic plantModel plant)
    (distinct : animalModel ≠ plantModel)
    (attribution : ∀ a x, avicennian a x ↔ a = intellect)
    (celestialOnly : ∀ a, ¬ aristotelian a plant)
    : (avicennian intellect animal ∧ avicennian intellect plant) ∧ (∃ a b, platonic a animal ∧ platonic b plant ∧ a ≠ b) ∧ ¬ aristotelian intellect plant := by
  exact ⟨⟨(attribution _ _).2 rfl,(attribution _ _).2 rfl⟩,⟨animalModel,plantModel,models.1,models.2,distinct⟩,celestialOnly _⟩

/-- ST I. 110.1, ad 3 What Augustine’s distributive claim supplies. -/
theorem each_visible_subject_having_a_governor_does_not_assign_a_distinct_governor_to_every_species
    (Body Spirit : Type)
    (animal plant : Body)
    (officer : Spirit)
    (charge : Spirit → Body → Prop)
    (different : animal ≠ plant)
    (office : charge officer animal ∧ charge officer plant)
    (each : ∀ x, ∃ a, charge a x)
    : (∀ x, ∃ a, charge a x) ∧ ¬ (∀ a x y, charge a x → charge a y → x = y) := by
  exact ⟨each,fun f => different (f _ _ _ office.1 office.2)⟩

/-- ST I. 110.1, ad 3 Wisdom assigns the charge. -/
theorem a_distribution_by_general_charge_does_not_assign_each_angel_a_natural_incapacity_for_the_other_bodily_kind
    (Agent Body : Type)
    (gardener : Agent)
    (plant animal : Body)
    (capable assigned : Agent → Body → Prop)
    (scope : ∀ x, capable gardener x)
    (allocation : assigned gardener plant ∧ ¬ assigned gardener animal)
    : (capable gardener animal ∧ ¬ assigned gardener animal) ∧ plant ≠ animal ∧ ¬ (∀ a x, capable a x → assigned a x) := by
  exact ⟨⟨scope _,allocation.2⟩,fun e => allocation.2 (e ▸ allocation.1),fun f => allocation.2 (f _ _ (scope _))⟩

end Aquinas.Prima
