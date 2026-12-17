import Scholasticism.Aquinas.LombardsAuthoritiesAndTheAccountsOfMutualIndwelling

namespace Aquinas.Prima

/-- ST I. 65.1, arg. 1 The enduring works and the passing things. -/
theorem opposed_duration_predicates_exclude_divine_authorship_only_if_they_describe_the_same_respect_of_each_visible_thing
    (Kind : Type)
    (body : Kind)
    (byGod permanent visible : Kind → Prop)
    (object : visible body)
    (preacher : ∀ x, byGod x → permanent x)
    (paul : ∀ x, visible x → ¬ permanent x)
    : ¬ byGod body ∧ ¬ (∀ x, visible x → byGod x) := by
  have h := fun c => paul _ object (preacher _ c)
  exact ⟨h,fun all => h (all _ object)⟩

/-- ST I. 65.1, arg. 2 The serpent and the heat of the sun. -/
theorem experiencing_a_creature_as_harmful_conflicts_with_the_goodness_of_creation_only_if_the_harm_makes_that_creature_bad_without_qualification
    (Person Kind : Type)
    (observer : Person)
    (creature : Kind)
    (harms : Kind → Person → Prop)
    (created good : Kind → Prop)
    (danger : harms creature observer)
    (evaluation : ∀ x p, harms x p → ¬ good x)
    (genesis : ∀ x, created x → good x)
    : ¬ good creature ∧ ¬ created creature := by
  have h := evaluation _ _ danger
  exact ⟨h,fun c => h (genesis _ c)⟩

/-- ST I. 65.1, arg. 3 The objects of attention. -/
theorem a_visible_creatures_becoming_an_occasion_of_aversion_excludes_its_creation_by_god_only_if_a_good_source_prevents_every_bad_use
    (Person Kind : Type)
    (viewer : Person)
    (body : Kind)
    (byGod : Kind → Prop)
    (drawsAway : Kind → Person → Prop)
    (caseGiven : drawsAway body viewer)
    (exclusion : ∀ x, byGod x → (∀ p, ¬ drawsAway x p))
    : ¬ byGod body ∧ (∃ x p, drawsAway x p) := by
  exact ⟨fun h => exclusion _ h _ caseGiven,⟨body,viewer,caseGiven⟩⟩

/-- ST I. 65.1, s. c. The scope of the psalm. -/
theorem the_makers_scope_over_heaven_earth_sea_and_their_contents_includes_a_bodily_creature_within_one_of_them
    (Kind : Type)
    (god sea fish : Kind)
    (inhabits makes : Kind → Kind → Prop)
    (visible : Kind → Prop)
    (water : makes god sea)
    (creature : inhabits fish sea ∧ visible fish)
    (contents : ∀ x, inhabits x sea → makes god x)
    : (makes god sea ∧ makes god fish) ∧ ¬ (∀ x, visible x → ¬ makes god x) := by
  have f := contents _ creature.1
  exact ⟨⟨water,f⟩,fun all => all _ creature.2 f⟩

/-- ST I. 65.1, co. A common perfection in different recipients. -/
theorem two_distinct_kinds_of_creature_receive_being_from_the_same_subsistent_source_under_the_participation_principle
    (Kind : Type)
    (god body spirit : Kind)
    (subsists participates : Kind → Prop)
    (receives derives : Kind → Kind → Prop)
    (divine : subsists god)
    (unreceived : ∀ x r, subsists x → ¬ receives r x)
    (multiplicity : ∀ x y, subsists x → subsists y → x ≠ y → (∃ r, receives r x ∨ receives r y))
    (division : ∀ x, subsists x ∨ participates x)
    (dependence : ∀ x, participates x → derives x god)
    (creatures : body ≠ god ∧ spirit ≠ god ∧ body ≠ spirit)
    : (participates body ∧ derives body god) ∧ (participates spirit ∧ derives spirit god) ∧ body ≠ spirit := by
  have h := the_unique_subsistent_source_causes_each_participant_by_the_principle_of_received_perfection Kind god subsists participates receives derives divine unreceived multiplicity division dependence
  exact ⟨h.1 _ creatures.1,h.1 _ creatures.2.1,creatures.2.2⟩

/-- ST I. 65.1, co. The god of this age. -/
theorem a_name_conferred_by_service_or_imitation_does_not_add_a_second_creator_of_the_world
    (Person : Type)
    (god rival worldly : Person)
    (serves callsGod creates : Person → Person → Prop)
    (devotion : serves worldly rival)
    (idiom : ∀ p q, serves p q → callsGod p q)
    (creation : creates god worldly)
    (unique : ∀ x, creates x worldly → x = god)
    (distinction : rival ≠ god)
    : (creates god worldly ∧ callsGod worldly rival ∧ ¬ creates rival worldly) ∧ ¬ (∀ p q, callsGod p q → creates q p) := by
  have n := idiom _ _ devotion
  have h := fun c => distinction (unique _ c)
  exact ⟨⟨creation,n,h⟩,fun all => h (all _ _ n)⟩

/-- ST I. 65.1, co. Two decisions about the Pauline title. -/
theorem the_identity_of_the_one_named_is_distinct_from_the_attachment_of_the_words_of_this_age_in_reading_paul
    (Person Kind : Type)
    (god devil : Person)
    (creatorReading devilReading transposed : Kind)
    (subject : Kind → Person)
    (qualifiesKnower : Kind → Prop)
    (first : subject creatorReading = god)
    (second : subject devilReading = devil)
    (third : subject transposed = god)
    (attachment : ¬ qualifiesKnower creatorReading ∧ qualifiesKnower transposed)
    (distinct : god ≠ devil)
    : (subject creatorReading = subject transposed ∧ creatorReading ≠ transposed) ∧ subject devilReading ≠ subject transposed := by
  refine ⟨⟨first.trans third.symm,fun e => attachment.1 (e.symm ▸ attachment.2)⟩,?_⟩
  intro e
  exact distinct (third.symm.trans (e.symm.trans second))

/-- ST I. 65.1, ad 1 Two respects of persistence. -/
theorem persistence_of_matter_is_consistent_with_the_loss_of_a_bodys_substantial_form
    (Kind : Type)
    (matter form substance place : Kind)
    (endures changes : Kind → Prop)
    (terrestrial : endures matter ∧ changes form)
    (celestial : endures substance ∧ changes place)
    (inSameRespect : ∀ x, endures x → ¬ changes x)
    : (matter ≠ form ∧ substance ≠ place) ∧ ¬ (∀ x, endures x) := by
  have f := inSameRespect _ terrestrial.1
  have p := inSameRespect _ celestial.1
  exact ⟨⟨fun e => f (e.symm ▸ terrestrial.2),fun e => p (e.symm ▸ celestial.2)⟩,fun all => inSameRespect _ (all _) terrestrial.2⟩

/-- ST I. 65.1, ad 1 Paul’s comparison of rewards. -/
theorem a_temporal_reward_can_pass_even_if_the_material_subject_of_that_reward_continues
    (Kind : Type)
    (object glory : Kind)
    (rewardLasts substrateLasts : Kind → Prop)
    (ordinary : ¬ rewardLasts object)
    (stable : substrateLasts object)
    (salvation : rewardLasts glory)
    : (substrateLasts object ∧ ¬ rewardLasts object) ∧ object ≠ glory ∧ ¬ (∀ x, substrateLasts x → rewardLasts x) := by
  exact ⟨⟨stable,ordinary⟩,fun e => ordinary (e.symm ▸ salvation),fun all => ordinary (all _ stable)⟩

/-- ST I. 65.1, ad 2 Good for whom and in what respect?. -/
theorem a_limited_creature_can_benefit_one_subject_and_harm_another_without_becoming_intrinsically_evil
    (Person Kind : Type)
    (patient : Person)
    (agent : Kind)
    (useful harmful : Kind → Person → Kind → Prop)
    (good evil : Kind → Prop)
    (first second : Kind)
    (limitedGood : good agent)
    (opposites : ∀ x, good x → ¬ evil x)
    (relations : useful agent patient first ∧ harmful agent patient second)
    (compared : ∀ a p r, useful a p r → ¬ harmful a p r)
    : (¬ evil agent ∧ first ≠ second) ∧ ¬ (∀ a p r, harmful a p r → evil a) := by
  have n := opposites _ limitedGood
  exact ⟨⟨n,fun e => compared _ _ _ (e ▸ relations.1) relations.2⟩,fun all => n (all _ _ _ relations.2)⟩

/-- ST I. 65.1, ad 3 A snare made out of a good creature. -/
theorem an_unwise_use_can_turn_the_creatures_attractiveness_into_a_snare_while_that_attractiveness_still_derives_from_its_good_source
    (Person Kind : Type)
    (foolish : Person)
    (body : Kind)
    (misuses diverted : Person → Kind → Prop)
    (attracts hasGood fromGod : Kind → Prop)
    (error : misuses foolish body)
    (occasion : ∀ p x, misuses p x → diverted p x)
    (attraction : ∀ p x, diverted p x → attracts x)
    (perfection : ∀ x, attracts x → hasGood x)
    (source : ∀ x, hasGood x → fromGod x)
    : (diverted foolish body ∧ fromGod body) ∧ ¬ (∀ p x, diverted p x → ¬ fromGod x) := by
  have d := occasion _ _ error
  have g := source _ (perfection _ (attraction _ _ d))
  exact ⟨⟨d,g⟩,fun all => all _ _ d g⟩

end Aquinas.Prima
