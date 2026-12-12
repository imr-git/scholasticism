import Scholasticism.Aquinas.SupplementAppendices

namespace Aquinas.Supplement

/-- ST App. 1.1. Does rest exclude every labor? (objection 1). -/
theorem the_objection_exhausts_the_dead_by_their_relation_to_the_lord
    (E : Type)
    (inLord suffersPurification : E → Prop)
    (rest : ∀ x, inLord x → ¬ suffersPurification x)
    (lost : ∀ x, ¬ inLord x → ¬ suffersPurification x)
    : ¬ (∃ x, suffersPurification x) := by
  rintro ⟨x, hx⟩
  by_cases h : inLord x
  · exact rest x h hx
  · exact lost x h hx

/-- ST App. 1.1. An argument from symmetry (objection 2). -/
theorem the_objection_transfers_immediacy_from_punishment_to_reward_by_symmetry
    (E : Type)
    (deadInCharity immediateReward intermediatePurification : E → Prop)
    (immediatePunishment : Prop)
    (deathInFault : immediatePunishment)
    (symmetry : immediatePunishment → ∀ x, deadInCharity x → immediateReward x)
    (timing : ∀ x, immediateReward x → ¬ intermediatePurification x)
    : ∀ x, deadInCharity x → ¬ intermediatePurification x := fun x hx => timing x (symmetry deathInFault x hx)

/-- ST App. 1.1. Are lesser faults and merely material goods symmetric? (objection 3). -/
theorem the_objection_pairs_unrewarded_material_goods_with_unpunished_lesser_faults
    (E : Type)
    (lesserFault materialGood : E)
    (hasPosthumousConsequence : E → Prop)
    (noReward : ¬ hasPosthumousConsequence materialGood)
    (mercyComparison : hasPosthumousConsequence lesserFault → hasPosthumousConsequence materialGood)
    : ¬ hasPosthumousConsequence lesserFault := fun hp => noReward (mercyComparison hp)

/-- ST App. 1.1. Gregory of Nyssa on unfinished purification (contrary argument 2). -/
theorem the_testimony_attributed_to_gregory_applies_to_unfinished_purification
    (E : Type)
    (departed : E)
    (friendOfChrist unfinishedBeforeDeath purifiedAfterDeath : E → Prop)
    (friendship : friendOfChrist departed)
    (unfinished : unfinishedBeforeDeath departed)
    (testimony : ∀ x, friendOfChrist x → unfinishedBeforeDeath x → purifiedAfterDeath x)
    : ∃ x, friendOfChrist x ∧ purifiedAfterDeath x := ⟨departed, friendship, testimony departed friendship unfinished⟩

/-- ST App. 1.1. Two senses of labor (reply 1). -/
theorem cessation_of_meritorious_work_does_not_imply_cessation_of_every_passive_experience
    (E : Type)
    (departed : E)
    (meritsByWorking undergoesPurification : E → Prop)
    (restFromMerit : ¬ meritsByWorking departed)
    (passiveExperience : undergoesPurification departed)
    : ¬ (∀ x, ¬ meritsByWorking x → ¬ undergoesPurification x) := fun h => h departed restFromMerit passiveExperience

/-- ST App. 1.1. Asymmetry of defect and perfection (reply 2). -/
theorem a_missing_condition_blocks_complete_good_without_its_converse_blocking_evil
    (E : Type)
    (saved lost : E)
    (hasDefect hasSomeGood hasPerfectGood reachesPunishment : E → Prop)
    (blemish : hasDefect saved)
    (perfection : ∀ x, hasPerfectGood x → ¬ hasDefect x)
    (survivingGood : hasSomeGood lost)
    (punishment : reachesPunishment lost)
    : ¬ hasPerfectGood saved ∧ (∃ y, hasSomeGood y ∧ reachesPunishment y) := ⟨fun h => perfection saved h blemish, ⟨lost, survivingGood, punishment⟩⟩

/-- ST App. 1.1. The difference between charity and mortal sin (reply 3). -/
theorem charity_excludes_what_is_contrary_to_it_but_can_coexist_with_a_remaining_temporal_debt
    (E : Type)
    (saved lost : E)
    (charity temporalDebt mortalFault hasMeritoriousReward : E → Prop)
    (savedState : charity saved)
    (remainder : temporalDebt saved)
    (mortalState : mortalFault lost)
    (impediment : ∀ x, mortalFault x → ¬ hasMeritoriousReward x)
    : (∃ x, charity x ∧ temporalDebt x) ∧ ¬ hasMeritoriousReward lost := ⟨⟨saved, savedState, remainder⟩, impediment lost mortalState⟩

/-- ST App. 1.2. Duration as an alleged test of identity (objection 1). -/
theorem different_durations_would_distinguish_two_fires_if_duration_belonged_to_each_fire_as_such
    (E F : Type)
    (purgatorialFire infernalFire : E)
    (duration : E → F)
    (finite everlasting : F)
    (temporary : duration purgatorialFire = finite)
    (permanent : duration infernalFire = everlasting)
    (distinction : finite ≠ everlasting)
    : purgatorialFire ≠ infernalFire := fun h => distinction (temporary.symm.trans ((congrArg duration h).trans permanent))

/-- ST App. 1.2. Different scriptural descriptions (objection 2). -/
theorem different_names_would_distinguish_their_objects_if_each_had_exactly_one_naming_profile
    (E F : Type)
    (purgatory hell : E)
    (storm : F)
    (namedBy : E → F → Prop)
    (psalm : namedBy hell storm)
    (purgatorialUsage : ¬ namedBy purgatory storm)
    : purgatory ≠ hell := fun heq => purgatorialUsage (heq ▸ psalm)

/-- ST App. 1.2. Paschasius in the baths (objection 3). -/
theorem the_account_of_paschas_grounds_an_exception_to_exclusively_infernal_location
    (E F : Type)
    (paschasius : E)
    (baths underworld : F)
    (placeOfPurification : E → F)
    (report : placeOfPurification paschasius = baths)
    (distinction : baths ≠ underworld)
    : ¬ (∀ x, placeOfPurification x = underworld) := fun h => distinction (report.symm.trans (h paschasius))

/-- ST App. 1.2. The gold and the straw (contrary argument 1). -/
theorem one_fire_can_have_unlike_effects_in_different_subjects
    (E F G : Type)
    (fire : E)
    (gold straw : F)
    (effect : E → F → G)
    (brightness smoke : G)
    (golden : effect fire gold = brightness)
    (stubble : effect fire straw = smoke)
    (distinctEffects : brightness ≠ smoke)
    : effect fire gold ≠ effect fire straw := fun h => distinctEffects (golden.symm.trans (h.trans stubble))

/-- ST App. 1.2. A comparison with the place of the patriarchs (contrary argument 2). -/
theorem the_argument_from_limbus_uses_a_monotonic_relation_between_dignity_and_proximity
    (E : Type)
    (fathers purification : E)
    (noHigherThan : E → E → Prop)
    (adjacentToHell : E → Prop)
    (relativeDignity : noHigherThan purification fathers)
    (descent : adjacentToHell fathers)
    (spatialPremise : ∀ x y, noHigherThan x y → adjacentToHell y → adjacentToHell x)
    : adjacentToHell purification := spatialPremise purification fathers relativeDignity descent

/-- ST App. 1.2. Substance and effect (reply 1). -/
theorem an_enduring_agent_can_have_a_temporally_bounded_effect
    (E F : Type)
    (fire : E)
    (person : F)
    (existsAt : E → Nat → Prop)
    (actsAt : E → F → Nat → Prop)
    (later : Nat)
    (substance : ∀ t, existsAt fire t)
    (completion : ¬ actsAt fire person later)
    : ∃ t, existsAt fire t ∧ ¬ actsAt fire person t := ⟨later, substance later, completion⟩

/-- ST App. 1.2. Names drawn from ends (reply 2). -/
theorem different_ends_of_punishment_allow_different_descriptions_of_a_common_fire
    (E F : Type)
    (fire : E)
    (cleansing affliction : F)
    (serves : E → F → Prop)
    (purifies : serves fire cleansing)
    (afflicts : serves fire affliction)
    (distinctEnds : cleansing ≠ affliction)
    : ∃ x y, x ≠ y ∧ serves fire x ∧ serves fire y := ⟨cleansing, affliction, distinctEnds, purifies, afflicts⟩

/-- ST App. 1.2. The scope of the extraordinary case (reply 3). -/
theorem a_dispensed_exception_does_not_violate_a_rule_expressly_restricted_to_ordinary_cases
    (E F : Type)
    (exceptional : E)
    (usualPlace otherPlace : F)
    (placeOf : E → F)
    (ordinary : E → Prop)
    (ordinaryRule : ∀ x, ordinary x → placeOf x = usualPlace)
    (report : placeOf exceptional = otherPlace)
    (distinctPlaces : otherPlace ≠ usualPlace)
    : ¬ ordinary exceptional := fun h => distinctPlaces (report.symm.trans (ordinaryRule exceptional h))

end Aquinas.Supplement
