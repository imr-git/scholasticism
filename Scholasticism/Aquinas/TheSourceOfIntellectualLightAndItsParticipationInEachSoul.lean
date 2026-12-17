import Scholasticism.Aquinas.WhyUnderstandingRequiresAnActualizingPowerAsWellAsARecipient

namespace Aquinas.Prima

/-- ST I. 79.4, arg. 1 John’s true light. -/
theorem johns_universal_light_would_exclude_local_intellectual_agency_only_if_a_first_illuminator_excluded_a_secondary_one
    (Person Kind : Type)
    (word individual : Person)
    (person : Kind)
    (illuminates : Person → Kind → Prop)
    (universal : ∀ p, illuminates word p)
    (separate : individual ≠ word)
    (exclusive : ∀ x y p, illuminates x p → illuminates y p → x = y)
    : illuminates word person ∧ ¬ illuminates individual person := by
  exact ⟨universal _,fun h => separate (exclusive _ _ _ h (universal _))⟩

/-- ST I. 79.4, arg. 2 Understanding at one time and not at another. -/
theorem intermittent_human_thought_excludes_a_perpetually_active_faculty_only_if_its_presence_requires_its_bearer_always_to_think
    (Kind : Type)
    (rest thinking : Kind)
    (understands : Kind → Prop)
    (possessesAgent : Prop)
    (intervals : ¬ understands rest ∧ understands thinking)
    (transfer : possessesAgent → (∀ t, understands t))
    : ¬ possessesAgent ∧ rest ≠ thinking := by
  exact ⟨fun h => intervals.1 (transfer h rest),fun e => intervals.1 (e ▸ intervals.2)⟩

/-- ST I. 79.4, arg. 3 Can one think whatever one wishes. -/
theorem a_failure_to_understand_at_will_disproves_the_joint_sufficiency_of_agent_recipient_and_desire_in_the_example
    (Kind : Type)
    (hardCase : Kind)
    (wills understands : Kind → Prop)
    (agent recipient : Prop)
    (attempt : wills hardCase ∧ ¬ understands hardCase)
    (passivePower : recipient)
    (enough : agent → recipient → (∀ x, wills x → understands x))
    : ¬ agent ∧ ¬ (∀ x, wills x → understands x) := by
  have n : ¬ (∀ x, wills x → understands x) := fun h => attempt.2 (h _ attempt.1)
  exact ⟨fun h => n (enough h passivePower),n⟩

/-- ST I. 79.4, arg. 4 The clause about the same respect. -/
theorem a_single_subject_is_excluded_from_having_both_powers_only_if_their_actuality_and_potentiality_concern_one_identical_respect
    (Kind : Type)
    (immateriality determinateForm : Kind)
    (actual potential : Kind → Prop)
    (activePower : actual immateriality)
    (passivePower : potential determinateForm)
    (opposition : ∀ r, actual r → ¬ potential r)
    : immateriality ≠ determinateForm ∧ ¬ (∃ r, actual r ∧ potential r) := by
  exact ⟨fun e => opposition _ activePower (e ▸ passivePower),fun ⟨r,h,k⟩ => opposition _ h k⟩

/-- ST I. 79.4, arg. 5 Power, affection and habit. -/
theorem an_intrinsic_power_would_exclude_participation_only_if_procession_from_the_souls_essence_were_an_exclusive_origin
    (Kind : Type)
    (light : Kind)
    (affection habit power flows participated : Kind → Prop)
    (classification : affection light ∨ habit light ∨ power light)
    (unsuitable : ¬ affection light ∧ ¬ habit light)
    (origin : ∀ x, power x → flows x)
    (exclusive : ∀ x, flows x → ¬ participated x)
    : power light ∧ flows light ∧ ¬ participated light := by
  have p := (classification.resolve_left unsuitable.1).resolve_left unsuitable.2
  have f := origin _ p
  exact ⟨p,f,exclusive _ f⟩

/-- ST I. 79.4, s. c. Both differences in soul. -/
theorem aristotles_location_of_both_differences_in_soul_assigns_it_both_roles_without_making_them_one_power
    (Person Kind : Type)
    (makes receives : Person)
    (soul productive receptive : Kind)
    (owner role : Person → Kind)
    (within : owner makes = soul ∧ owner receives = soul)
    (distinctRoles : productive ≠ receptive)
    (offices : role makes = productive ∧ role receives = receptive)
    : (owner makes = owner receives ∧ makes ≠ receives) ∧ ¬ (∀ x y, owner x = owner y → x = y) := by
  have own := within.1.trans within.2.symm
  have d : makes ≠ receives := fun e => distinctRoles (offices.1.symm.trans ((congrArg role e).trans offices.2))
  exact ⟨⟨own,d⟩,fun all => d (all _ _ own)⟩

/-- ST I. 79.4, co. Why a higher source is required. -/
theorem learning_what_was_not_yet_known_witnesses_the_imperfection_from_which_aquinas_reasons_to_a_higher_intellectual_source
    (Person Kind : Type)
    (human : Person)
    (truth : Kind)
    (originally learned : Person → Kind → Prop)
    (perfect : Person → Prop)
    (supports : Person → Person → Prop)
    (later : learned human truth ∧ ¬ originally human truth)
    (complete : ∀ p, perfect p → (∀ f, learned p f → originally p f))
    (participation : ∀ p, ¬ perfect p → (∃ h, perfect h ∧ supports h p))
    : ¬ perfect human ∧ (∃ h, h ≠ human ∧ perfect h ∧ supports h human) := by
  have n : ¬ perfect human := fun h => later.2 (complete _ h _ later.1)
  obtain ⟨source,h,k⟩ := participation _ n
  exact ⟨n,⟨source,fun e => n (e ▸ h),h,k⟩⟩

/-- ST I. 79.4, co. Universal and particular agents of one effect. -/
theorem the_suns_universal_contribution_to_generation_and_the_parents_own_power_can_terminate_in_one_offspring
    (Kind : Type)
    (sun parent offspring : Kind)
    (causes : Kind → Kind → Prop)
    (generatedBy nourishedBy : Kind → Kind → Prop)
    (universal : causes sun offspring)
    (parental : generatedBy offspring parent)
    (intrinsic : ∀ x y, generatedBy x y → causes y x)
    (noSelf : ∀ x, ¬ generatedBy x x)
    (food : nourishedBy parent parent)
    (two : sun ≠ parent)
    : (offspring ≠ parent ∧ causes sun offspring ∧ causes parent offspring) ∧ ¬ (∀ x y z, causes x z → causes y z → x = y) := by
  have p := generation_reaches_another_individual Kind parent offspring generatedBy nourishedBy parental noSelf food
  have c := intrinsic _ _ parental
  exact ⟨⟨p.1,universal,c⟩,fun all => two (all _ _ _ universal c)⟩

/-- ST I. 79.4, co. Arguing from the act we experience. -/
theorem a_persons_own_act_of_abstraction_requires_an_intrinsic_principle_while_the_light_for_that_act_can_be_received
    (Person Kind : Type)
    (human divine : Person)
    (abstraction : Kind)
    (personallyPerforms intrinsicPower : Person → Kind → Prop)
    (participates : Person → Person → Prop)
    (experience : personallyPerforms human abstraction)
    (inherent : ∀ x f, personallyPerforms x f → intrinsicPower x f)
    (fromAbove : participates human divine)
    : (intrinsicPower human abstraction ∧ participates human divine) ∧ ¬ (∀ x f, intrinsicPower x f → ¬ participates x divine) := by
  have h := participated_intellectual_light_is_intrinsic_to_the_soul Person Kind human divine abstraction personallyPerforms intrinsicPower participates experience inherent fromAbove
  exact ⟨h,fun all => all _ _ h.1 h.2⟩

/-- ST I. 79.4, co. Themistius on the sun and its light. -/
theorem one_sun_is_compatible_with_distinct_illuminations_in_two_recipients
    (Person Kind : Type)
    (first second : Person)
    (sun : Kind)
    (light : Person → Kind)
    (source : Kind → Kind)
    (inEye : Kind → Person)
    (commonSource : source (light first) = sun ∧ source (light second) = sun)
    (reception : inEye (light first) = first ∧ inEye (light second) = second)
    (distinctEyes : first ≠ second)
    : (source (light first) = source (light second) ∧ light first ≠ light second) ∧ ¬ (∀ x y, source x = source y → x = y) := by
  have common := commonSource.1.trans commonSource.2.symm
  have d : light first ≠ light second := fun e => distinctEyes (reception.1.symm.trans ((congrArg inEye e).trans reception.2))
  exact ⟨⟨common,d⟩,fun all => d (all _ _ common)⟩

/-- ST I. 79.4, co. Identifying the source in divine revelation. -/
theorem identifying_the_creator_as_the_source_of_participated_light_requires_the_theological_premises_about_creation_and_beatitude
    (Kind : Type)
    (higher god soul : Kind)
    (creates blesses givesLight : Kind → Kind → Prop)
    (theology : creates god soul ∧ blesses god soul)
    (uniqueSource : ∀ x, creates x soul → blesses x soul → x = god)
    (identification : creates higher soul ∧ blesses higher soul)
    (received : givesLight higher soul)
    : higher = god ∧ givesLight god soul ∧ creates god soul ∧ blesses god soul := by
  have h := uniqueSource _ identification.1 identification.2
  exact ⟨h,h ▸ received,theology⟩

/-- ST I. 79.4, ad 1 A universal cause and its participated power. -/
theorem universal_illumination_and_a_power_received_by_each_person_can_hold_without_identifying_any_recipient_with_the_word
    (Person Kind : Type)
    (word human : Person)
    (power : Kind)
    (bestows has : Person → Kind → Prop)
    (derives : Kind → Person → Prop)
    (gift : bestows word power ∧ derives power word)
    (receiver : has human power)
    (distinct : human ≠ word)
    : ((∃ p, has human p ∧ bestows word p ∧ derives p word) ∧ human ≠ word) ∧ ¬ (∀ x y p, has x p → bestows y p → x = y) := by
  exact ⟨⟨⟨power,receiver,gift.1,gift.2⟩,distinct⟩,fun all => distinct (all _ _ _ receiver gift.1)⟩

/-- ST I. 79.4, ad 1 The two scopes of illumination in the commentary on John. -/
theorem universal_natural_light_and_the_rule_that_all_gracious_illumination_comes_from_the_word_have_different_quantifier_scope
    (Kind : Type)
    (person : Kind)
    (human naturallyLit graciouslyLit fromWord : Kind → Prop)
    (universal : ∀ x, human x → naturallyLit x)
    (onlySource : ∀ x, graciouslyLit x → fromWord x)
    (caseHuman : human person ∧ ¬ graciouslyLit person)
    : (naturallyLit person ∧ (∀ x, graciouslyLit x → fromWord x)) ∧ ¬ (∀ x, human x → graciouslyLit x) := by
  exact ⟨⟨universal _ caseHuman.1,onlySource⟩,fun all => caseHuman.2 (all _ caseHuman.1)⟩

/-- ST I. 79.4, ad 2 Which intellect is said to think without interruption. -/
theorem intellect_in_act_and_the_constant_readiness_of_an_agent_offer_two_readings_of_aristotles_continuity
    (Kind : Type)
    (awake resting : Kind)
    (agentReady recipientReady understands : Kind → Prop)
    (agent : agentReady awake ∧ agentReady resting)
    (receiver : recipientReady awake ∧ ¬ recipientReady resting)
    (joint : ∀ t, understands t ↔ agentReady t ∧ recipientReady t)
    : (understands awake ∧ ¬ understands resting) ∧ ¬ (∀ t, agentReady t → understands t) := by
  have yes := (joint awake).2 ⟨agent.1,receiver.1⟩
  have no : ¬ understands resting := fun x => receiver.2 ((joint resting).1 x).2
  exact ⟨⟨yes,no⟩,fun all => no (all _ agent.2)⟩

/-- ST I. 79.4, ad 3 Images, disposition and the order of inference. -/
theorem an_ever_available_power_of_abstraction_does_not_supply_the_missing_images_or_principles_for_a_particular_conclusion
    (Kind : Type)
    (learner : Kind)
    (underlyingPower images principles conclusion : Kind → Prop)
    (powers : underlyingPower learner)
    (missing : ¬ images learner ∨ ¬ principles learner)
    (prerequisite : ∀ p, conclusion p → images p ∧ principles p)
    : (underlyingPower learner ∧ ¬ conclusion learner) ∧ ¬ (∀ p, underlyingPower p → conclusion p) := by
  have no : ¬ conclusion learner := fun h => missing.elim (fun k => k (prerequisite _ h).1) (fun k => k (prerequisite _ h).2)
  exact ⟨⟨powers,no⟩,fun all => no (all _ powers)⟩

/-- ST I. 79.4, ad 4 Two respects of potency and act. -/
theorem the_soul_and_the_phantasm_have_complementary_actualities_under_immateriality_and_under_determinate_content
    (Person Kind : Type)
    (soul image : Person)
    (immateriality content : Kind)
    (actual : Person → Kind → Prop)
    (soulSide : actual soul immateriality ∧ ¬ actual soul content)
    (imageSide : actual image content ∧ ¬ actual image immateriality)
    : (immateriality ≠ content ∧ soul ≠ image) ∧ ¬ (∀ s r t, actual s r → actual s t) := by
  exact ⟨⟨fun e => soulSide.2 (e ▸ soulSide.1),fun e => imageSide.2 (e ▸ soulSide.1)⟩,fun all => soulSide.2 (all _ _ _ soulSide.1)⟩

/-- ST I. 79.4, ad 5 Two orders of derivation. -/
theorem a_power_flowing_from_the_souls_created_essence_can_be_derived_from_its_creator_through_that_essence
    (Kind : Type)
    (higher soul power : Kind)
    (immediate derives : Kind → Kind → Prop)
    (creation : derives soul higher)
    (fromEssence : immediate power soul)
    (inclusion : ∀ x y, immediate x y → derives x y)
    (order : ∀ x y z, derives x y → derives y z → derives x z)
    (distinct : soul ≠ higher)
    : (immediate power soul ∧ derives power higher ∧ derives power soul) ∧ ¬ (∀ x y z, immediate x y → derives x z → y = z) := by
  have localCause := inclusion _ _ fromEssence
  have origin := order _ _ _ localCause creation
  exact ⟨⟨fromEssence,origin,localCause⟩,fun all => distinct (all _ _ _ fromEssence origin)⟩

end Aquinas.Prima
