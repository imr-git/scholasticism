import Scholasticism.Aquinas.TheObjectOfGloryItsWitnessAndTheEndOfPraiseDisputed

namespace Aquinas.TheEndsOfCapitalVicesAndGregorysSevenDaughtersOfVaingloryDisputed

/-- II-II.132.4, arg. 1. The objection treats a vice that always arises from another as incapable of being capital. This would exclude vainglory only under this stronger interpretation of being a head. -/
theorem an_origin_in_pride_excludes_capital_status_only_if_capital_causes_must_themselves_have_no_origin
    {V : Type}
    (arisesFrom : V → V → Prop)
    (capital : V → Prop)
    (vainglory pride : V)
    (source : arisesFrom vainglory pride)
    (uncaused : ∀ v w, capital v → ¬ arisesFrom v w) :
    ¬ capital vainglory := fun h => uncaused vainglory pride h source

/-- II-II.132.4, arg. 2. The objection relies on honor as a cause of glory and on ambition’s omission from the capital list. Its inference requires the additional premise that a cause must share any priority of its effect in the order of desire. -/
theorem the_temporal_priority_of_honor_to_glory_excludes_the_latter_as_capital_only_if_it_also_fixes_the_order_of_motives
    {V : Type}
    (givesRiseTo : V → V → Prop)
    (capitalMotive : V → Prop)
    (desireForHonor desireForGlory : V)
    (sequence : givesRiseTo desireForHonor desireForGlory)
    (honor : ¬ capitalMotive desireForHonor)
    (transfer : ∀ a b, givesRiseTo a b → capitalMotive b → capitalMotive a) :
    ¬ capitalMotive desireForGlory := fun h => honor (transfer desireForHonor desireForGlory sequence h)

/-- II-II.132.4, arg. 3. The objector considers moral gravity and the intrinsic worth of the desired good. To exclude capital status these would have to exhaust the forms of relevant priority, leaving no place for the subjective attractiveness emphasized in the answer. -/
theorem fragility_of_glory_and_the_possibility_of_venial_fault_challenge_capital_status_under_two_restricted_measures_of_priority
    {V : Type}
    (capital alwaysGrave intrinsicPriority : V → Prop)
    (vainglory : V)
    (sometimesVenial : ¬ alwaysGrave vainglory)
    (fragile : ¬ intrinsicPriority vainglory)
    (restriction : ∀ v, capital v → alwaysGrave v ∨ intrinsicPriority v) :
    ¬ capital vainglory := fun h => (restriction vainglory h).elim sometimesVenial fragile

/-- II-II.132.4, s. c.. Gregory lists vainglory among the seven in Moralia 31. The earlier analysis of capital vice as direction by an end makes this classification applicable to a boast made for recognition. -/
theorem gregorys_enumeration_allows_a_boast_to_be_directed_by_vainglory_when_display_is_its_chosen_end
    {A V : Type}
    (forEndOf guidedBy : A → V → Prop)
    (capital : V → Prop)
    (vainglory : V)
    (boast : A)
    (gregory : capital vainglory)
    (aim : forEndOf boast vainglory)
    (direction : ∀ a v, capital v → forEndOf a v → guidedBy a v) :
    guidedBy boast vainglory := Aquinas.CapitalVicesAndTheRelationshipBetweenGregorysAndIsidoresListsDisputed.gregorys_listing_of_avarice_as_capital_can_be_used_with_the_earlier_rule_of_direction_by_an_end forEndOf guidedBy capital vainglory boast gregory aim direction

/-- II-II.132.4, ad 1. Aquinas places pride as queen over the special capital motives. The earlier result about avarice applies to the chain from pride through vainglory to the further fault it can motivate. -/
theorem the_general_role_of_pride_allows_vainglory_to_receive_a_motive_and_to_supply_one
    {V : Type}
    (motivates : V → V → Prop)
    (pride vainglory boast : V)
    (fromPride : motivates pride vainglory)
    (toBoast : motivates vainglory boast) :
    ∃ v, (∃ prior, motivates prior v) ∧ (∃ later, motivates v later) := Aquinas.CapitalVicesAndTheRelationshipBetweenGregorysAndIsidoresListsDisputed.a_vice_can_be_motivated_by_another_and_in_turn_motivate_a_further_fault motivates pride vainglory boast fromPride toBoast

/-- II-II.132.4, ad 2. The reply distinguishes causal orders. Praise brings a good to public notice. Anticipation of that notice can make the praise desirable as a means. -/
theorem honor_can_cause_recognition_while_the_desire_for_recognition_explains_why_the_honor_is_sought
    {A : Type}
    (praise makesKnown occasionsGlory soughtAsMeans : A → Prop)
    (acclaim : A)
    (honor : praise acclaim)
    (testimony : ∀ a, praise a → makesKnown a)
    (effect : ∀ a, makesKnown a → occasionsGlory a)
    (purpose : ∀ a, occasionsGlory a → soughtAsMeans a) :
    occasionsGlory acclaim ∧ soughtAsMeans acclaim := let h := Aquinas.VaingloryAndManifestation.magnanimity_has_a_relation_to_glory_through_honor_and_praise praise makesKnown occasionsGlory acclaim honor testimony effect; ⟨h,purpose acclaim h⟩

/-- II-II.132.4, ad 3. Capital vice is principal as a motive. In a case where the original act is venial yet disposes the person to a graver choice, the capacity to motivate and the original act’s gravity differ. -/
theorem a_venial_faults_attraction_can_explain_other_choices_even_when_the_original_choice_is_not_mortal
    {A : Type}
    (disposesTo : A → A → Prop)
    (mortal : A → Prop)
    (firstAct later : A)
    (source : ¬ mortal firstAct)
    (laterFault : mortal later)
    (disposition : disposesTo firstAct later) :
    ∃ a, ¬ mortal a ∧ (∃ b, mortal b ∧ disposesTo a b) := ⟨firstAct,source,⟨later,laterFault,disposition⟩⟩

/-- II-II.132.5, arg. 1. The objection assigns boasting to pride and takes pride to precede vainglory. Its proposed exclusion requires making the relation to pride as inward source incompatible with the relation to glory as an end. -/
theorem describing_a_boast_as_a_species_of_pride_does_not_by_itself_identify_its_end
    {A : Type}
    (prideAsSource gloryAsEnd : A → Prop)
    (boast : A)
    (gregory : prideAsSource boast)
    (exclusion : ∀ a, prideAsSource a → ¬ gloryAsEnd a) :
    ¬ gloryAsEnd boast := exclusion boast gregory

/-- II-II.132.5, arg. 2. The objection attributes discord and contention to anger. Distinct capital vices exclude a second causal attribution only if the effect has at most one such motive. -/
theorem classifying_anger_separately_from_vainglory_does_not_entail_a_unique_motive_for_a_quarrel
    {A V : Type}
    (moves : V → A → Prop)
    (anger vainglory : V)
    (quarrel : A)
    (angerMoves : moves anger quarrel)
    (distinct : anger ≠ vainglory)
    (unique : ∀ v w a, moves v a → moves w a → v = w) :
    ¬ moves vainglory quarrel := fun h => distinct (unique anger vainglory quarrel angerMoves h)

/-- II-II.132.5, arg. 3. Chrysostom warns against vainglory in mercy although almsgiving is customary. This challenges identification of every occasion of vainglory with the special class of novelty. -/
theorem a_familiar_act_of_mercy_can_be_an_occasion_of_vainglory_without_an_undertaking_that_seeks_novelty
    {A : Type}
    (occasionOfVainglory unusual : A → Prop)
    (alms : A)
    (chrysostom : occasionOfVainglory alms)
    (customary : ¬ unusual alms) :
    ¬ (∀ a, occasionOfVainglory a → unusual a) := fun h => customary (h alms chrysostom)

/-- The seven names in II-II.132.5, with the explanation Aquinas gives of Gregory’s classification. -/
inductive DaughterOfVainglory where
  | boasting | novelty | hypocrisy | obstinacy | discord | contention | disobedience
  deriving DecidableEq

inductive ModeOfDisplay where
  | directSpeech | directRealDeed | directFeignedDeed
  | resistsInIntellect | resistsInWill | resistsInSpeech | resistsInDeed
  deriving DecidableEq

def daughterAt : ModeOfDisplay → DaughterOfVainglory
  | .directSpeech => .boasting
  | .directRealDeed => .novelty
  | .directFeignedDeed => .hypocrisy
  | .resistsInIntellect => .obstinacy
  | .resistsInWill => .discord
  | .resistsInSpeech => .contention
  | .resistsInDeed => .disobedience

theorem gregorys_seven_daughters_are_classified_by_three_forms_of_direct_display_and_four_forms_of_refusal_to_yield :
    (∀ d : DaughterOfVainglory, ∃ m, daughterAt m = d) ∧
    (∀ a b, daughterAt a = daughterAt b → a = b) := by
  constructor
  · intro d
    cases d
    exact ⟨.directSpeech,rfl⟩
    exact ⟨.directRealDeed,rfl⟩
    exact ⟨.directFeignedDeed,rfl⟩
    exact ⟨.resistsInIntellect,rfl⟩
    exact ⟨.resistsInWill,rfl⟩
    exact ⟨.resistsInSpeech,rfl⟩
    exact ⟨.resistsInDeed,rfl⟩
  · intro a b
    cases a <;> cases b <;> simp [daughterAt]

/-- II-II.132.5, ad 1. Aquinas compares the inward source in arrogance with the further aim of the outward boast. Aristotle’s gain-seeking alternative shows why an attribution to vainglory depends on the particular further end. -/
theorem the_inward_source_of_a_boast_is_compatible_with_its_being_ordered_outwardly_to_recognition
    {A : Type}
    (proudSource seeksGlory seeksGain : A → Prop)
    (display bargaining : A)
    (source : proudSource display)
    (honor : seeksGlory display)
    (alternative : seeksGain bargaining ∧ ¬ seeksGlory bargaining) :
    (∃ a, proudSource a ∧ seeksGlory a) ∧ ¬ (∀ a, seeksGain a → seeksGlory a) := ⟨⟨display,source,honor⟩,fun h => alternative.2 (h bargaining alternative.1)⟩

/-- II-II.132.5, ad 2. The reply adds a specific evaluation to anger’s part in discord and contention: the person treats refusal to yield as a source of distinction. Removing this condition defeats this explanation of the quarrel. -/
theorem the_explanation_by_anger_also_calls_for_the_glory_attached_to_not_yielding
    {A : Type}
    (angry prizesNotYielding angerWithVainglory : A → Prop)
    (response : A)
    (passion : angry response)
    (willingnessToYield : ¬ prizesNotYielding response)
    (explanation : ∀ a, angerWithVainglory a → prizesNotYielding a) :
    angry response ∧ ¬ angerWithVainglory response := ⟨passion,fun h => willingnessToYield (explanation response h)⟩

/-- II-II.132.5, ad 3. The reply evaluates preference for display over a neighbor’s good. The earlier argument from 1 Corinthians 13 permits the outward alms to occur without charity; the customary character of the deed concerns a separate issue. -/
theorem giving_customary_alms_for_display_can_fail_the_order_of_charity_without_seeking_a_novel_deed
    {P : Type}
    (givesAlms hasCharity seeksNovelty : P → Prop)
    (giver : P)
    (outward : givesAlms giver)
    (vanity : ¬ hasCharity giver)
    (customary : ¬ seeksNovelty giver) :
    ¬ (∀ p, givesAlms p → hasCharity p) ∧ ¬ seeksNovelty giver := ⟨Aquinas.AlmsAndTheWorksOfMercyDisputed.pauls_distribution_of_all_ones_goods_is_a_possible_outward_act_without_charity givesAlms hasCharity giver outward vanity,customary⟩

end Aquinas.TheEndsOfCapitalVicesAndGregorysSevenDaughtersOfVaingloryDisputed
