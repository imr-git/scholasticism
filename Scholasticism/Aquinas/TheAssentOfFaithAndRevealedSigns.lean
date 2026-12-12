import Scholasticism.Aquinas.PropheticSightAndKnowledgeFromEffects

namespace Aquinas.Prima

/-- ST I. 12.13, arg. 1 Moses united to the unknown. -/
theorem a_shared_limit_on_knowledge_of_the_essence_compares_two_modes_only_if_that_limit_fixes_all_their_contents
    (Kind : Type)
    (grace nature : Kind)
    (essenceUnknown : Kind → Prop)
    (extent : Kind → Nat)
    (common : essenceUnknown grace ∧ essenceUnknown nature)
    (allThatMatters : ∀ x y, essenceUnknown x → essenceUnknown y → extent x = extent y)
    : extent grace = extent nature := allThatMatters _ _ common.1 common.2

/-- ST I. 12.13, arg. 2 The sacred veils in Dionysius. -/
theorem use_of_phantasms_in_both_modes_implies_equal_knowledge_only_if_the_mode_of_illumination_is_irrelevant
    (Kind : Type)
    (natural revealed : Kind)
    (usesImage : Kind → Prop)
    (depth : Kind → Nat)
    (modes : usesImage natural ∧ usesImage revealed)
    (independence : ∀ x y, usesImage x → usesImage y → depth x = depth y)
    : depth natural = depth revealed := independence _ _ modes.1 modes.2

/-- ST I. 12.13, arg. 3 Gregory on belief in the unseen. -/
theorem gregorys_exclusion_of_sight_from_faith_would_exclude_knowledge_only_on_a_visual_criterion
    (Kind : Type)
    (article : Kind)
    (believed seen cognized : Kind → Prop)
    (faith : believed article)
    (gregory : ∀ k, believed k → ¬ seen k)
    (criterion : ∀ k, cognized k → seen k)
    : ¬ cognized article := fun h => gregory _ faith (criterion _ h)

/-- ST I. 12.13, s. c. The rulers and the Spirit’s disclosure. -/
theorem pauls_distinction_between_disclosed_wisdom_and_the_princes_ignorance_gives_a_witness_of_unequal_knowledge
    (Kind : Type)
    (wisdom : Kind)
    (spiritReveals apostleKnows princesKnow : Kind → Prop)
    (paul : spiritReveals wisdom ∧ ¬ princesKnow wisdom)
    (reception : ∀ k, spiritReveals k → apostleKnows k)
    : ∃ k, apostleKnows k ∧ ¬ princesKnow k := ⟨wisdom,reception _ paul.1,paul.2⟩

/-- ST I. 12.13, co. The dove and the voice at the baptism. -/
theorem a_divinely_formed_sign_and_its_explanatory_disclosure_extend_the_ordinary_range
    (Kind Person : Type)
    (sign : Person)
    (truth : Kind)
    (natural grace : Kind → Prop)
    (revealed : Person → Prop)
    (signifies : Person → Kind → Prop)
    (retains : ∀ k, natural k → grace k)
    (baptism : revealed sign ∧ signifies sign truth ∧ ¬ natural truth)
    (interprets : ∀ f k, revealed f → signifies f k → grace k)
    : (∀ k, natural k → grace k) ∧ (∃ k, grace k ∧ ¬ natural k) := revealed_signs_extend_what_is_known Kind Person natural grace signifies revealed retains ⟨sign,truth,baptism⟩ interprets

/-- ST I. 12.13, ad 1 A revealed distinction despite common ignorance. -/
theorem a_trinitarian_truth_can_be_known_by_revelation_without_quidditative_knowledge_of_god
    (Kind : Type)
    (trinity : Kind)
    (naturallyKnown revealedKnown : Kind → Prop)
    (knowsEssence : Prop)
    (revelation : revealedKnown trinity)
    (naturalLimit : ¬ naturallyKnown trinity)
    (wayfarer : ¬ knowsEssence)
    : ¬ knowsEssence ∧ ¬ (∀ k, revealedKnown k → naturallyKnown k) := ⟨wayfarer,fun all => naturalLimit (all _ revelation)⟩

/-- ST I. 12.13, ad 2 The light by which the sign is understood. -/
theorem greater_light_can_yield_greater_understanding_even_if_a_phantasm_is_common
    (Person Kind : Type)
    (first second : Person)
    (image : Kind)
    (uses : Person → Kind → Prop)
    (light understanding : Person → Nat)
    (shared : uses first image ∧ uses second image)
    (stronger : light first < light second)
    (efficacy : ∀ x y, uses x image → uses y image → light x < light y → understanding x < understanding y)
    : (uses first image ∧ uses second image) ∧ understanding first < understanding second := ⟨shared,efficacy _ _ shared.1 shared.2 stronger⟩

/-- ST I. 12.13, ad 3 The witness and the demonstrator. -/
theorem the_witnesses_vision_can_explain_determinate_faith_without_conferring_the_believers_own_science
    (Person Kind : Type)
    (witness believer : Person)
    (article : Kind)
    (sees assents knowsScientifically : Person → Kind → Prop)
    (trusts : Person → Person → Prop)
    (source : sees witness article ∧ trusts believer witness)
    (testimony : ∀ p q k, trusts p q → sees q k → assents p k)
    (unseen : ¬ sees believer article)
    (science : ∀ p k, knowsScientifically p k → sees p k)
    : assents believer article ∧ ¬ knowsScientifically believer article := ⟨testimony _ _ _ source.2 source.1,fun h => unseen (science _ _ h)⟩

end Aquinas.Prima
