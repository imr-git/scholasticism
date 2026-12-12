import Scholasticism.Aquinas.MatterInPotencyAncestralOriginAndInheritedCondition

namespace Aquinas.TheAncestralConditionAndTheTitheOfLevi

/-- III.31.7, arg. 1. The objection joins Wisdom 7 to Christ as the Wisdom of God. Its negative conclusion about every antecedent stage requires treating the condition at assumption as already present at all prior stages. -/
theorem the_purity_of_what_wisdom_assumes_does_not_date_its_condition_in_every_ancestor_without_a_continuity_premise
    {T : Type}
    (pure : T → Prop)
    (assumption ancestor : T)
    (wisdom : pure assumption)
    (permanence : pure assumption → pure ancestor) :
    pure ancestor := permanence wisdom

/-- III.31.7, ad 1. Aquinas specifies the condition at assumption as cleansed of infection. The point permits different conditions at the ancestral and assumed stages, while accepting Wisdom’s exclusion of impurity in the latter. -/
theorem cleansing_before_assumption_permits_a_real_ancestral_defect_without_an_impurity_in_the_flesh_assumed
    {T : Type}
    (underFault cleansed : T → Prop)
    (ancestral assumed : T)
    (prior : underFault ancestral)
    (assumption : cleansed assumed)
    (removal : ∀ t, cleansed t → ¬ underFault t) :
    (underFault ancestral ∧ ¬ underFault assumed) ∧ ancestral ≠ assumed := by
  have pure := removal _ assumption
  exact ⟨⟨prior,pure⟩,fun same => pure (same ▸ prior)⟩

/-- III.31.7, arg. 2. Damascene’s first-fruits language is compared with humanity before sin. Similarity to that state supports the conclusion about the intervening ancestors only if similarity of condition entails its continuous preservation. -/
theorem calling_the_assumed_nature_first_fruits_suggests_uninterrupted_purity_only_if_resemblance_guarantees_continuity
    {F : Type}
    (resemblesOriginal pureThroughout : F → Prop)
    (flesh : F)
    (firstFruits : resemblesOriginal flesh)
    (persistence : ∀ f, resemblesOriginal f → pureThroughout f) :
    pureThroughout flesh := persistence _ firstFruits

/-- III.31.7, ad 2. Aquinas construes the likeness to the original state as a likeness of condition. A model with purity at the original and assumed stages but a different intervening condition separates that likeness from uninterrupted persistence. -/
theorem agreement_in_purity_at_two_stages_does_not_force_purity_at_all_intermediate_stages
    {T : Type}
    (pure : T → Prop)
    (original middle assumed : T)
    (endpoints : pure original ∧ pure assumed)
    (middleCondition : ¬ pure middle) :
    (pure original ∧ pure assumed) ∧ ¬ (∀ t, pure t) := ⟨endpoints,fun uninterrupted => middleCondition (uninterrupted middle)⟩

/-- III.31.7, arg. 3. The objection takes Augustine’s language of remedy in human nature to mean an already existing uninfected portion. Even granting that every actual remedy must be uninfected, the argument needs the further identification of ancestral potential and actual remedy. -/
theorem the_claim_that_the_wound_and_its_remedy_were_present_together_needs_actual_remedy_before_it_entails_past_immunity
    {P : Type}
    (inAncestry actualRemedy immune : P → Prop)
    (remedy : P)
    (presence : inAncestry remedy)
    (reading : ∀ p, inAncestry p → actualRemedy p)
    (health : ∀ p, actualRemedy p → immune p) :
    immune remedy := health _ (reading _ presence)

/-- III.31.7, ad 3. Aquinas distinguishes an actual wound from the ancestral power of producing the line in which the remedy would arise. The presence of the latter need not be the actual presence of a sinless part in those ancestors. -/
theorem the_prior_wound_and_an_origin_from_which_its_remedy_will_arise_can_coexist_before_the_remedy_is_actual
    {T : Type}
    (wound originOfRemedy actualRemedy : T → Prop)
    (beforeChrist : T)
    (injury : wound beforeChrist)
    (promise : originOfRemedy beforeChrist)
    (notYet : ¬ actualRemedy beforeChrist) :
    (wound beforeChrist ∧ originOfRemedy beforeChrist) ∧ ¬ (∀ t, originOfRemedy t → actualRemedy t) := ⟨⟨injury,promise⟩,fun all => notYet (all _ promise)⟩

/-- III.31.7, s. c.. The contrary reasons through Mary and Aquinas’s historical premise about her own conception. The deduction attributes the ancestral condition to the source in the fathers; it says nothing by itself about present fault in Christ. -/
theorem a_condition_predicated_of_the_ancestral_line_as_a_whole_reaches_the_origin_from_mary_in_that_ancestral_respect
    {P : Type}
    (belongsToMaternalLine liableInAncestor : P → Prop)
    (origin : P)
    (mediation : belongsToMaternalLine origin)
    (ancientCondition : ∀ p, belongsToMaternalLine p → liableInAncestor p) :
    liableInAncestor origin := ancientCondition _ mediation

/-- III.31.8, arg. 1. Hebrews says Levi was tithed in Abraham. The objection supposes that the reasoning holds for every descendant simply on account of ancestry. The formal reconstruction records the universal premise and its consequence for the two cases. -/
theorem the_analogy_with_levis_tithe_would_include_christ_only_if_material_lineage_alone_sufficed
    {P : Type}
    (line tithed : P → Prop)
    (levi christ : P)
    (descendants : line levi ∧ line christ)
    (generalization : ∀ p, line p → tithed p) :
    tithed levi ∧ tithed christ := ⟨generalization _ descendants.1,generalization _ descendants.2⟩

/-- III.31.8, arg. 2. The objection identifies Mary as tithed in Abraham and Christ as receiving flesh from her. Deriving the child’s tithe requires a rule that this attribution follows maternal flesh irrespective of the manner of the child’s own origin. -/
theorem the_argument_from_marys_tithe_depends_on_a_rule_that_passes_every_priestly_attribution_from_the_mother_to_the_child
    {P : Type}
    (receives : P → P → Prop)
    (tithed : P → Prop)
    (child mary : P)
    (kin : receives child mary)
    (mother : tithed mary)
    (parity : ∀ c m, receives c m → tithed m → tithed c) :
    tithed child := parity _ _ kin mother

/-- III.31.8, ad 2. Aquinas gives Mary’s distinct manner of origin as his reason for attributing the tithe to her. Applying the earlier III.31.8 inference to Christ leaves his actual maternal descent untouched while excluding this attribution in the child. -/
theorem the_mothers_ancestral_attribution_can_differ_from_the_childs_attribution_under_the_same_typological_rule
    {P : Type}
    (christ mary : P)
    (lineage seminal tithed : P → Prop)
    (birth : lineage christ)
    (extraordinary : ¬ seminal christ)
    (necessary : ∀ p, tithed p → seminal p)
    (mother : lineage mary ∧ seminal mary)
    (inherited : ∀ p, lineage p → seminal p → tithed p) :
    (tithed mary ∧ lineage christ) ∧ ¬ tithed christ := by
  have child := Aquinas.Tertia.bodily_descent_alone_does_not_make_christ_a_tithe_payer_in_abraham P christ lineage seminal tithed birth extraordinary necessary
  exact ⟨⟨inherited _ mother.1 mother.2,child.1⟩,child.2⟩

/-- III.31.8, arg. 3. The argument uses Augustine’s typology of tithing as confessing the need for a remedy. Its application to Christ requires translating an ancestral condition from the preceding article into a need for healing of the flesh as actually his. -/
theorem an_ancestral_need_for_healing_entails_tithing_of_christ_only_if_that_need_is_transferred_to_his_own_flesh_as_assumed
    {P : Type}
    (ancestralNeed personalNeed tithed : P → Prop)
    (christ : P)
    (ancestry : ancestralNeed christ)
    (transfer : ∀ p, ancestralNeed p → personalNeed p)
    (tithe : ∀ p, personalNeed p → tithed p) :
    tithed christ := tithe _ (transfer _ ancestry)

/-- III.31.8, ad 3. The reply distinguishes the flesh as referred to the quality of the parents from the flesh as actually in Christ. The difference between before and after cleansing in the preceding reply gives a countercase to transfer from ancestry without qualification. -/
theorem the_tithed_ancestor_and_the_flesh_as_actually_christs_do_not_bear_the_same_condition
    {T : Type}
    (dependent cleansed : T → Prop)
    (ancestral assumed : T)
    (prior : dependent ancestral)
    (cure : cleansed assumed)
    (healed : ∀ t, cleansed t → ¬ dependent t) :
    (dependent ancestral ∧ ¬ dependent assumed) ∧ ancestral ≠ assumed := by
  exact cleansing_before_assumption_permits_a_real_ancestral_defect_without_an_impurity_in_the_flesh_assumed dependent cleansed ancestral assumed prior cure healed

/-- III.31.8, arg. 4. The fourth objection imagines a father paying a priest and his son becoming a greater pontiff. The example challenges an unrestricted transfer of the payer’s rank to every child without regard to the source of office. Aquinas accepts that point while qualifying the Levitical case. -/
theorem a_fathers_payment_to_a_priest_does_not_alone_fix_the_rank_of_a_son_in_a_different_office
    {P : Type}
    (pays higherThanRecipient : P → Prop)
    (father son : P)
    (parent : pays father ∧ ¬ higherThanRecipient father)
    (office : higherThanRecipient son) :
    (pays father ∧ higherThanRecipient son) ∧ ¬ (higherThanRecipient son → higherThanRecipient father) := ⟨⟨parent.1,office⟩,fun transfer => parent.2 (transfer office)⟩

/-- III.31.8, ad 4. Aquinas contrasts the Levitical priesthood traced through flesh with the priesthood of Christ through spiritual grace. Father–child descent alone does not determine the latter rank. The two applications occupy different inferential domains. -/
theorem the_inference_from_an_ancestors_payment_depends_on_an_office_descending_with_the_flesh
    {P : Type}
    (hereditary grantedByGrace inheritsRank : P → Prop)
    (levi christ : P)
    (levitical : hereditary levi)
    (linked : ∀ p, hereditary p → inheritsRank p)
    (christs : grantedByGrace christ ∧ ¬ inheritsRank christ) :
    (inheritsRank levi ∧ grantedByGrace christ) ∧ ¬ (∀ p, grantedByGrace p → inheritsRank p) := ⟨⟨linked _ levitical,christs.1⟩,fun all => christs.2 (all _ christs.1)⟩

/-- III.31.8, s. c.. Augustine interprets the tithe in relation to the need disclosed by the wound. Christ takes material from the lineage as the source of the remedy, without acquiring the wound in his own flesh. Applying the necessary condition for being tithed gives the negative conclusion. -/
theorem augustines_wound_and_medicine_distinction_rules_out_the_ancestral_tithe_for_the_one_who_supplies_the_remedy
    {P : Type}
    (medicine wounded tithed : P → Prop)
    (christ : P)
    (restore : medicine christ)
    (pure : ∀ p, medicine p → ¬ wounded p)
    (confession : ∀ p, tithed p → wounded p) :
    medicine christ ∧ ¬ tithed christ := ⟨restore,fun levy => pure _ restore (confession _ levy)⟩

/-- III.31.8, co.. Lombard III.3 c.3 and Aquinas both use Augustine’s Literal Meaning of Genesis X.19.34–20.35 on Hebrews 7. Levi and Christ share material ancestry, but the former belongs to a hereditary priesthood. The earlier result supplies unequal tithe attributions. Aquinas adds the relation of the Levitical office to the higher priesthood figured by Melchizedek. -/
theorem the_levitical_tithe_and_the_priesthood_of_melchizedek_require_more_than_christs_descent_from_abraham
    {P : Type}
    (levi christ : P)
    (lineage seminal tithed subordinate : P → Prop)
    (common : lineage levi ∧ lineage christ)
    (levite : seminal levi)
    (exception : ¬ seminal christ)
    (need : ∀ p, tithed p → seminal p)
    (attribution : ∀ p, lineage p → seminal p → tithed p)
    (priestly : ∀ p, tithed p → subordinate p) :
    (subordinate levi ∧ ¬ tithed christ) ∧ ¬ (∀ p, lineage p → tithed p) := by
  have prior := Lombard.levi_and_christ_share_lineage_without_sharing_the_levitical_tithe levi christ lineage seminal tithed common levite exception need attribution
  exact ⟨⟨priestly _ prior.1.1,prior.1.2⟩,prior.2⟩

end Aquinas.TheAncestralConditionAndTheTitheOfLevi
