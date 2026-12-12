import Scholasticism.Lombard.ImageSoulAndParadiseArguments
import Scholasticism.Aquinas.ThePrayerForFiveBrothersMonicasSilenceAndSamuelsAppearance

namespace Aquinas.Prima

/-- ST I. 90.1, arg. 1 From breathing to the substance breathed. -/
theorem the_breath_in_genesis_would_require_divine_material_only_if_what_an_agent_emits_is_always_its_own_substance
    (Agent Thing : Type)
    (god human : Agent)
    (soul air : Thing)
    (emits ownMaterial : Agent → Thing → Prop)
    (figurative : emits god soul)
    (airCase : emits human air ∧ ¬ ownMaterial human air)
    : ((∀ x t, emits x t → ownMaterial x t) → ownMaterial god soul) ∧ ¬ (∀ x t, emits x t → ownMaterial x t) := by
  exact ⟨fun law => law _ _ figurative,fun law => airCase.2 (law _ _ airCase.1)⟩

/-- ST I. 90.1, arg. 2 The transition from act to pure act. -/
theorem calling_a_simple_form_an_act_does_not_remove_its_unrealized_capacity_to_know
    (Thing : Type)
    (soul : Thing)
    (simple actualizes potential pureAct : Thing → Prop)
    (form : simple soul ∧ actualizes soul)
    (learns : potential soul)
    (pure : ∀ t, pureAct t → ¬ potential t)
    : (simple soul ∧ actualizes soul ∧ ¬ pureAct soul) ∧ ¬ (∀ t, simple t → actualizes t → pureAct t) := by
  have no := fun h => pure _ h learns
  exact ⟨⟨form.1,form.2,no⟩,fun law => no (law _ form.1 form.2)⟩

/-- ST I. 90.1, arg. 3 The two senses of being different. -/
theorem ruling_out_composition_by_differences_would_establish_identity_only_if_every_distinction_used_such_a_difference
    (Thing : Type)
    (god soul : Thing)
    (byConstituent : Thing → Thing → Prop)
    (simple : ¬ byConstituent god soul)
    : ((∀ x y, x ≠ y → byConstituent x y) → god = soul) ∧ (god ≠ soul → ¬ (∀ x y, x ≠ y → byConstituent x y)) := by
  classical
  constructor
  · intro every
    by_contra ne
    exact simple (every _ _ ne)
  · exact fun ne every => simple (every _ _ ne)

/-- ST I. 90.1, s. c. Augustine answers Vincent Victor. -/
theorem the_son_and_the_created_soul_give_augustines_distinction_between_being_from_the_divine_nature_and_being_made_by_god
    (Thing : Type)
    (son soul : Thing)
    (madeByGod fromDivineNature sharesNature : Thing → Prop)
    (maker : madeByGod soul)
    (different : ¬ sharesNature soul)
    (sonship : fromDivineNature son)
    (transfer : ∀ t, fromDivineNature t → sharesNature t)
    : (sharesNature son ∧ ¬ fromDivineNature soul) ∧ (son ≠ soul ∧ ¬ (∀ t, madeByGod t → fromDivineNature t)) := by
  have same := transfer _ sonship
  have no := fun h => different (transfer _ h)
  exact ⟨⟨same,no⟩,fun eq => different (eq ▸ same),fun all => no (all _ maker)⟩

/-- ST I. 90.1, co. Three tests of identity of nature. -/
theorem capacity_to_learn_reception_from_external_things_and_plurality_of_powers_supply_three_independent_tests_of_divine_substance
    (Thing : Type)
    (soul god : Thing)
    (potential receptive plural : Thing → Prop)
    (ofSubstance : Thing → Thing → Prop)
    (learning : potential soul)
    (divine : ¬ potential god)
    (natural : ∀ x y, ofSubstance x y → (potential x ↔ potential y))
    (received : receptive soul)
    (lacks : ¬ receptive god)
    (diverse : plural soul)
    (one : ¬ plural god)
    : ¬ ofSubstance soul god ∧ ¬ (receptive soul ↔ receptive god) ∧ ¬ (plural soul ↔ plural god) := by
  have no := a_potential_intellect_cannot_share_the_divine_substance Thing soul god potential ofSubstance learning divine natural
  exact ⟨no,fun iff => lacks (iff.mp received),fun iff => one (iff.mp diverse)⟩

/-- ST I. 90.1, co. Two material accounts of the soul. -/
theorem the_corporeal_first_principle_and_the_manichaeans_bound_light_require_a_common_material_nature
    (Thing : Type)
    (soul light element : Thing)
    (bodily : Thing → Prop)
    (fromElement partOf : Thing → Thing → Prop)
    (spirit : ¬ bodily soul)
    (elementBody : bodily element)
    (lightBody : bodily light)
    (principle : ∀ x y, fromElement x y → bodily y → bodily x)
    (division : ∀ x y, partOf x y → bodily y → bodily x)
    : (¬ fromElement soul element ∧ ¬ partOf soul light) ∧ soul ≠ light := by
  exact ⟨⟨fun h => spirit (principle _ _ h elementBody),fun h => spirit (division _ _ h lightBody)⟩,fun eq => spirit (eq.symm ▸ lightBody)⟩

/-- ST I. 90.1, co. The world soul and Varro’s account. -/
theorem the_division_of_the_world_into_bodily_parts_does_not_entail_division_of_its_governing_principle_into_individual_minds
    (Body Mind : Type)
    (human cosmos : Body)
    (principle : Body → Mind)
    (bodilyPart mentalPart : Body → Body → Prop)
    (portions : Mind → Mind → Prop)
    (body : bodilyPart human cosmos)
    (meaning : ∀ x y, mentalPart x y ↔ portions (principle x) (principle y))
    (separate : ¬ portions (principle human) (principle cosmos))
    : (bodilyPart human cosmos ∧ ¬ mentalPart human cosmos) ∧ ¬ (∀ x y, bodilyPart x y → mentalPart x y) := by
  have no := fun h => separate ((meaning _ _).mp h)
  exact ⟨⟨body,no⟩,fun all => no (all _ _ body)⟩

/-- ST I. 90.1, ad 1 The activity attributed by Genesis. -/
theorem genesis_can_name_the_lifegiving_act_of_a_spiritual_creator_and_even_a_human_breather_emits_air_acquired_from_elsewhere
    (Agent Organ : Type)
    (god human : Agent)
    (has : Agent → Organ → Prop)
    (givesLife usesOrgan exhales emittedOwnSubstance : Agent → Prop)
    (spirit : ∀ organ, ¬ has god organ)
    (requirement : ∀ x, usesOrgan x → (∃ organ, has x organ))
    (breath : givesLife god)
    (air : exhales human ∧ ¬ emittedOwnSubstance human)
    : (givesLife god ∧ ¬ usesOrgan god) ∧ ¬ (∀ x, exhales x → emittedOwnSubstance x) := by
  have h := Lombard.a_spiritual_creator_needs_no_bodily_organ_for_the_giving_of_life god has givesLife usesOrgan spirit requirement breath
  exact ⟨h,fun law => air.2 (law _ air.1)⟩

/-- ST I. 90.1, ad 2 Simplicity and participated existence. -/
theorem a_simple_essence_can_receive_its_act_of_being_while_pure_act_cannot_have_being_by_participation
    (Thing : Type)
    (soul : Thing)
    (simple participates ownExistence pureAct : Thing → Prop)
    (form : simple soul ∧ participates soul)
    (received : ∀ x, participates x → ¬ ownExistence x)
    (pure : ∀ x, pureAct x → ownExistence x)
    : (simple soul ∧ ¬ ownExistence soul ∧ ¬ pureAct soul) ∧ ¬ (∀ x, simple x → pureAct x) := by
  have no := received _ form.2
  have imp := fun h => no (pure _ h)
  exact ⟨⟨form.1,no,imp⟩,fun rule => imp (rule _ form.1)⟩

/-- ST I. 90.1, ad 3 Where the regress of differences stops. -/
theorem the_differences_dividing_human_and_ass_do_not_require_another_pair_of_differences_to_distinguish_them
    (Species Mark : Type)
    (human ass : Species)
    (rational irrational : Mark)
    (mark : Species → Mark)
    (further : Mark → Mark → Prop)
    (one : mark human = rational)
    (two : mark ass = irrational)
    (opposed : rational ≠ irrational)
    (terminate : ¬ further rational irrational)
    : (human ≠ ass ∧ rational ≠ irrational) ∧ ¬ (∀ x y, x ≠ y → further x y) := by
  exact ⟨⟨fun eq => opposed (one.symm.trans ((congrArg mark eq).trans two)),opposed⟩,fun law => terminate (law _ _ opposed)⟩

end Aquinas.Prima
