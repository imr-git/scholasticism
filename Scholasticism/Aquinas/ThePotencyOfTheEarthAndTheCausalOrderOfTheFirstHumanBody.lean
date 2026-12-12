import Scholasticism.Aquinas.TheClayOfGenesisTheMeasureOfAMixtureAndTheOrganOfTouch

namespace Aquinas.Prima

/-- ST I. 91.2, arg. 1 Augustine on the ordering of bodies. -/
theorem care_for_bodily_things_through_ministers_does_not_assign_to_the_minister_every_act_by_which_they_are_formed
    (Agent Work : Type)
    (servant : Agent)
    (growth : Work)
    (disposes originates : Agent → Work → Prop)
    (occasion : disposes servant growth)
    (subordinate : ¬ originates servant growth)
    : (∃ x w, disposes x w ∧ ¬ originates x w) ∧ ¬ (∀ x w, disposes x w → originates x w) := by
  exact ⟨⟨servant,growth,occasion,subordinate⟩,fun law => subordinate (law _ _ occasion)⟩

/-- ST I. 91.2, arg. 2 The premise attributed to Albumasar. -/
theorem the_exclusion_of_extreme_climates_does_not_make_a_temperate_climate_a_sufficient_cause_of_human_generation
    (Case : Type)
    (withParent withoutParent : Case)
    (temperate parent births : Case → Prop)
    (climates : temperate withParent ∧ temperate withoutParent)
    (contrast : parent withParent ∧ ¬ parent withoutParent)
    (need : ∀ x, births x → parent x)
    (actual : births withParent)
    : (births withParent ∧ ¬ births withoutParent) ∧ ¬ (∀ x, temperate x → births x) := by
  have no := fun h => contrast.2 (need _ h)
  exact ⟨⟨actual,no⟩,fun all => no (all _ climates.2)⟩

/-- ST I. 91.2, arg. 3 From all natural changes to the first formation. -/
theorem the_first_motion_of_a_natural_order_reaches_the_first_formation_only_under_an_unrestricted_claim_about_every_change
    (Change : Type)
    (formation : Change)
    (bodily natural fromHeaven : Change → Prop)
    (body : bodily formation)
    (course : ∀ c, bodily c → natural c → fromHeaven c)
    : (natural formation → fromHeaven formation) ∧ (¬ fromHeaven formation → ¬ (∀ c, bodily c → natural c)) := by
  exact ⟨course _ body,fun no every => no (course _ body (every _ body))⟩

/-- ST I. 91.2, arg. 4 The type of preexistence in the six days. -/
theorem a_causal_provision_for_two_possible_ways_of_forming_adam_need_not_determine_which_one_is_actual
    (Effect : Type)
    (mature gradual : Effect)
    (foreseen occurs lower : Effect → Prop)
    (known : foreseen mature)
    (factive : ∀ e, foreseen e → occurs e)
    (course : lower gradual)
    (exclusive : occurs mature → ¬ occurs gradual)
    : (occurs mature ∧ ¬ occurs gradual) ∧ ¬ (∀ e, lower e → occurs e) := by
  have h := Lombard.the_lower_causal_course_does_not_necessitate_the_first_mans_formation mature gradual foreseen occurs lower known factive course exclusive
  exact ⟨⟨h.1,exclusive h.1⟩,h.2⟩

/-- ST I. 91.2, s. c. Sirach’s two clauses about the earth. -/
theorem creation_from_earth_and_return_to_earth_in_sirach_name_a_maker_and_a_material_without_identifying_them
    (Thing : Type)
    (god earth human : Thing)
    (forms fromMatter returnsTo : Thing → Thing → Prop)
    (verse : forms god human ∧ fromMatter human earth)
    (endPoint : returnsTo human earth)
    (distinction : god ≠ earth)
    : (forms god human ∧ fromMatter human earth ∧ returnsTo human earth) ∧ (∃ a m, forms a human ∧ fromMatter human m ∧ a ≠ m) := by
  exact ⟨⟨verse.1,verse.2,endPoint⟩,⟨god,earth,verse.1,verse.2,distinction⟩⟩

/-- ST I. 91.2, co. What the maker brings into being. -/
theorem the_generation_of_a_material_composite_requires_a_preceding_material_form_on_the_natural_account
    (Agent Effect : Type)
    (pure : Agent)
    (composite : Effect)
    (generates : Agent → Effect → Prop)
    (materialForm : Agent → Prop)
    (materialProduct : Effect → Prop)
    (product : materialProduct composite)
    (likeness : ∀ a e, generates a e → materialProduct e → materialForm a)
    (separate : ¬ materialForm pure)
    : ¬ generates pure composite ∧ ¬ (∀ e, materialProduct e → generates pure e) := by
  have no := fun h => separate (likeness _ _ h product)
  exact ⟨no,fun all => no (all _ product)⟩

/-- ST I. 91.2, co. The first human in the series. -/
theorem the_absence_of_a_prior_human_parent_excludes_generation_while_leaving_the_material_of_the_first_body_available
    (Thing : Type)
    (body clay : Thing)
    (ordinary direct : Thing → Prop)
    (prior material : Thing → Thing → Prop)
    (alternatives : ordinary body ∨ direct body)
    (generation : ∀ b, ordinary b → (∃ p, prior p b))
    (first : ∀ p, ¬ prior p body)
    (earth : material clay body)
    : (direct body ∧ material clay body) ∧ ¬ ordinary body := by
  have h := the_first_human_body_lacks_a_prior_human_generator Thing body ordinary direct prior alternatives generation first
  have no : ¬ ordinary body := by
    intro birth
    obtain ⟨p,hp⟩ := generation _ birth
    exact first p hp
  exact ⟨⟨h,earth⟩,no⟩

/-- ST I. 91.2, ad 1 What angelic help could mean. -/
theorem gathering_the_dust_at_resurrection_and_restoring_life_assign_different_acts_to_the_respective_agents
    (Agent : Type)
    (angel god : Agent)
    (gathers raises : Agent → Prop)
    (service : gathers angel)
    (restoration : raises god)
    (rule : ∀ a, raises a → a = god)
    (difference : angel ≠ god)
    : (gathers angel ∧ ¬ raises angel) ∧ raises god ∧ ¬ (∀ a, gathers a → raises a) := by
  have no := fun h => difference (rule _ h)
  exact ⟨⟨service,no⟩,restoration,fun all => no (all _ service)⟩

/-- ST I. 91.2, ad 2 The difference between a cooperating and a sufficient cause. -/
theorem aristotles_human_parent_and_sun_jointly_contribute_on_a_model_in_which_celestial_power_alone_is_insufficient
    (Case : Type)
    (normal unseeded : Case)
    (parent sun generated : Case → Prop)
    (ordinary : parent normal ∧ sun normal)
    (seedless : sun unseeded ∧ ¬ parent unseeded)
    (natural : ∀ x, generated x ↔ (parent x ∧ sun x))
    : (generated normal ∧ ¬ generated unseeded) ∧ ¬ (∀ x, sun x → generated x) := by
  have no := fun h => seedless.2 ((natural _).mp h).1
  exact ⟨⟨(natural _).mpr ordinary,no⟩,fun law => no (law _ seedless.1)⟩

/-- ST I. 91.2, ad 3 A restriction to natural changes. -/
theorem the_revival_of_the_dead_supplies_a_bodily_change_outside_the_proposed_universal_of_celestial_motion
    (Change : Type)
    (revival : Change)
    (bodily natural celestial : Change → Prop)
    (restored : bodily revival ∧ ¬ celestial revival)
    (heavens : ∀ x, bodily x → natural x → celestial x)
    : (bodily revival ∧ ¬ natural revival) ∧ ¬ (∀ x, bodily x → celestial x) := by
  exact ⟨⟨restored.1,fun h => restored.2 (heavens _ restored.1 h)⟩,fun all => restored.2 (all _ restored.1)⟩

/-- ST I. 91.2, ad 4 Two meanings of preexistence in a causal principle. -/
theorem a_substrate_suitable_for_adams_body_can_be_available_when_no_preexisting_creature_has_the_active_power_to_form_it
    (Work : Type)
    (natural adam : Work)
    (passiveCapacity activeCapacity : Work → Prop)
    (ordinary : passiveCapacity natural ∧ activeCapacity natural)
    (original : passiveCapacity adam ∧ ¬ activeCapacity adam)
    : (passiveCapacity natural ∧ activeCapacity natural) ∧ (passiveCapacity adam ∧ ¬ activeCapacity adam) ∧ natural ≠ adam ∧ ¬ (∀ w, passiveCapacity w → activeCapacity w) := by
  exact ⟨ordinary,original,fun eq => original.2 (eq ▸ ordinary.2),fun rule => original.2 (rule _ original.1)⟩

end Aquinas.Prima
