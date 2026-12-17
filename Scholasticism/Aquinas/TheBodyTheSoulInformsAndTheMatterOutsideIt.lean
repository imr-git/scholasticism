import Scholasticism.Aquinas.ApostolicPreachingAndWhatTheAngelsLearnFromItsFulfilment

namespace Aquinas.Prima

/-- ST I. 117.3, arg. 1 Gregory’s two Petrine examples. -/
theorem the_contrast_between_peters_prayer_and_his_rebuke_does_not_identify_a_natural_power_over_matter
    (Event : Type)
    (tabitha rebuke : Event)
    (prayer exercise gift : Event → Prop)
    (petition : prayer tabitha ∧ ¬ exercise tabitha)
    (authority : exercise rebuke)
    (granted : ∀ e, exercise e → gift e)
    : (prayer tabitha ∧ exercise rebuke ∧ gift rebuke ∧ tabitha ≠ rebuke) ∧ ¬ (∀ e, prayer e → exercise e) := by
  exact ⟨⟨petition.1,authority,granted _ authority,fun eq => petition.2 (eq ▸ authority)⟩,fun all => petition.2 (all _ petition.1)⟩

/-- ST I. 117.3, arg. 2 The gloss on the Galatians. -/
theorem the_use_of_a_popular_expression_for_envy_does_not_by_itself_establish_that_an_eye_can_physically_harm_another_person
    (Reading : Type)
    (apostolic physical : Reading)
    (attested assertsEffect : Reading → Prop)
    (text : attested apostolic)
    (figurative : ¬ assertsEffect apostolic)
    (speculation : assertsEffect physical)
    : (attested apostolic ∧ apostolic ≠ physical) ∧ ¬ (∀ r, attested r → assertsEffect r) := by
  exact ⟨⟨text,fun eq => figurative (eq ▸ speculation)⟩,fun all => figurative (all _ text)⟩

/-- ST I. 117.3, arg. 3 Warmth in anger and cold in fear. -/
theorem the_souls_affecting_its_own_living_body_leaves_open_its_power_over_a_body_to_which_it_is_not_united
    (Body : Type)
    (own external : Body)
    (united response : Body → Prop)
    (rank : Body → Nat)
    (organism : united own ∧ response own)
    (outside : ¬ united external)
    (lower : rank external < rank own)
    (internalRoute : ∀ b, response b → united b)
    : (response own ∧ rank external < rank own ∧ ¬ response external) ∧ ¬ (∀ x y, response x → rank y < rank x → response y) := by
  have n : ¬ response external := fun h => outside (internalRoute _ h)
  exact ⟨⟨organism.2,lower,n⟩,fun all => n (all _ _ organism.2 lower)⟩

/-- ST I. 117.3, s. c. The meaning of obedience to a nod. -/
theorem the_exclusive_obedience_of_matter_to_the_creators_nod_still_allows_an_agent_to_use_existing_bodily_causes
    (Agent : Type)
    (creator minister : Agent)
    (atWill applies : Agent → Prop)
    (exclusive : ∀ x, atWill x → x = creator)
    (serves : applies minister)
    (created : minister ≠ creator)
    : (applies minister ∧ ¬ atWill minister) ∧ ¬ (∀ x, applies x → atWill x) := by
  have n : ¬ atWill minister := fun h => created (exclusive _ h)
  exact ⟨⟨serves,n⟩,fun all => n (all _ serves)⟩

/-- ST I. 117.3, co. The two qualifications for direct formation. -/
theorem a_soul_can_use_a_bodily_cause_without_possessing_either_of_the_two_modes_of_directly_giving_form_to_external_matter
    (Agent : Type)
    (soul god : Agent)
    (composite direct employs : Agent → Prop)
    (difference : soul ≠ god)
    (simple : ¬ composite soul)
    (modes : ∀ x, direct x → x = god ∨ composite x)
    (mediated : employs soul)
    : (employs soul ∧ ¬ direct soul) ∧ ¬ (∀ a, employs a → direct a) := by
  have n := a_human_soul_cannot_immediately_reform_extrinsic_matter Agent soul god composite direct difference simple modes
  exact ⟨⟨mediated,n⟩,fun all => n (all _ mediated)⟩

/-- ST I. 117.3, ad 1 The granted power in Gregory. -/
theorem the_power_gregory_ascribes_to_the_children_of_god_has_the_same_gift_character_as_their_adoptive_sonship
    (Agent Sign : Type)
    (peter : Agent)
    (event : Sign)
    (adopted : Agent → Prop)
    (byGift byNature : Agent → Sign → Prop)
    (sonship : adopted peter)
    (sign : byGift peter event)
    (distinction : ¬ byNature peter event)
    : (adopted peter ∧ byGift peter event ∧ ¬ byNature peter event) ∧ ¬ (∀ x e, adopted x → byGift x e → byNature x e) := by
  exact ⟨⟨sonship,sign,distinction⟩,fun all => distinction (all _ _ sonship sign)⟩

/-- ST I. 117.3, ad 2 Two historical explanations of the reported look. -/
theorem a_bodily_intermediate_in_the_historical_account_of_a_look_blocks_the_inference_to_direct_control_of_external_matter
    (Cause : Type)
    (imagination organism medium recipient : Cause)
    (affects : Cause → Cause → Prop)
    (internal : affects imagination organism)
    (transmission : affects organism medium)
    (reception : affects medium recipient)
    (indirect : ¬ affects imagination recipient)
    : (∃ x y, affects imagination x ∧ affects x y ∧ affects y recipient) ∧ ¬ (∀ x y z w, affects x y → affects y z → affects z w → affects x w) := by
  exact ⟨⟨organism,medium,internal,transmission,reception⟩,fun chain => indirect (chain _ _ _ _ internal transmission reception)⟩

/-- ST I. 117.3, ad 3 An appetite exercised through an organ. -/
theorem the_organic_seat_of_sensitive_appetite_limits_the_direct_bodily_concomitant_of_a_human_apprehension
    (Body : Type)
    (own external : Body)
    (united reacts changesThrough : Body → Prop)
    (organ : united own ∧ reacts own)
    (separate : ¬ united external)
    (immediate : ∀ b, reacts b → united b)
    (medium : changesThrough external)
    : (reacts own ∧ ¬ reacts external ∧ changesThrough external) ∧ ¬ (∀ b, changesThrough b → reacts b) := by
  have n : ¬ reacts external := fun h => separate (immediate _ h)
  exact ⟨⟨organ.2,n,medium⟩,fun all => n (all _ medium)⟩

end Aquinas.Prima
