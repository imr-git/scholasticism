import Scholasticism.Aquinas.TertiaEucharisticPresence
import Scholasticism.Aquinas.FaithInTheInstitutionAndTheModeOfBodilyPresence

namespace Aquinas.TheBeginningsOfPresenceAndTheLimitsOfAnnihilation

/-- III.75.2, arg. 1. The objection treats Damascene’s language of conjunction as a conjunction of two then-existing constituents. It needs the conjunction to persist after the change in order to infer contemporaneous bread and body. -/
theorem conjoining_two_present_things_would_imply_remaining_bread_if_the_conjunction_itself_persisted_after_the_change
    {T : Type}
    (afterward : T)
    (joined bread body : T → Prop)
    (reading : joined afterward)
    (coexist : ∀ t, joined t → bread t ∧ body t) :
    bread afterward ∧ body afterward := coexist _ reading

/-- III.75.2, ad 1. Aquinas construes the union of divinity with bread and wine as divine power acting to make the body and blood. The operative relation concerns the input to a change and need not persist as coexistence after it. -/
theorem power_operative_upon_bread_can_produce_a_new_terminus_without_the_bread_remaining_afterward
    {T : Type}
    (before after : T)
    (divinePowerActsOnBread breadSubstance bodyPresent : T → Prop)
    (operation : divinePowerActsOnBread before)
    (input : ∀ t, divinePowerActsOnBread t → breadSubstance t)
    (output : bodyPresent after)
    (resultRule : ∀ t, bodyPresent t → ¬ breadSubstance t) :
    (breadSubstance before ∧ ¬ breadSubstance after) ∧ before ≠ after := by
  have first := input _ operation
  have last := resultRule _ output
  exact ⟨⟨first,last⟩,fun h => last (h ▸ first)⟩

/-- III.75.2, arg. 2. Water remains in baptism and chrism in confirmation. An invariance principle extending the feature to the Eucharist is needed for the objection. -/
theorem the_persistence_of_baptismal_water_implies_the_persistence_of_bread_only_if_all_the_rites_share_that_feature
    {R : Type}
    (baptism confirmation eucharist : R)
    (remains : R → Prop)
    (twoRites : remains baptism ∧ remains confirmation)
    (parity : ∀ x y, remains x → remains y) :
    remains eucharist := parity _ _ twoRites.1

/-- III.75.2, ad 2. Aquinas distinguishes the indwelling of Christ himself in this rite from the mode of other rites. The question can thus be decided differently while covering rites of one Church. -/
theorem the_mode_of_containing_christ_can_distinguish_the_eucharist_from_rites_whose_earthly_materials_remain
    {R : Type}
    (baptism eucharist : R)
    (materialRemains containsChristInThisMode : R → Prop)
    (prior : materialRemains baptism)
    (properMode : containsChristInThisMode eucharist)
    (limitGiven : ∀ r, containsChristInThisMode r → ¬ materialRemains r) :
    materialRemains baptism ∧ ¬ materialRemains eucharist ∧ ¬ (∀ x y, materialRemains x → materialRemains y) := by
  have noBread := limitGiven _ properMode
  exact ⟨prior,noBread,fun all => noBread (all _ _ prior)⟩

/-- III.75.2, arg. 3. The objector assigns the sign of ecclesial unity to the making of one loaf from many grains and makes remaining substance necessary for the sign’s continued use. -/
theorem the_many_grains_figure_would_require_remaining_bread_substance_if_only_that_substance_could_support_the_sign
    {T : Type}
    (after : T)
    (signifiesUnity breadRemains : T → Prop)
    (unity : signifiesUnity after)
    (exclusiveGround : ∀ t, signifiesUnity t → breadRemains t) :
    breadRemains after := exclusiveGround _ unity

/-- III.75.2, ad 3. The sign can persist through the remaining appearances. Lombard IV.11 had distinguished that continuity from a conclusion about contemporaneous bread and body. Aquinas applies the distinction to ecclesial signification. -/
theorem the_appearance_that_recalls_one_bread_can_sustain_the_unity_sign_without_entailing_remaining_bread_substance
    {T : Type}
    (before after : T)
    (substance appearance body signifiesUnity : T → Prop)
    (original : substance before)
    (sign : appearance after)
    (presence : body after)
    (change : ∀ t, body t → ¬ substance t)
    (reading : ∀ t, appearance t → signifiesUnity t) :
    signifiesUnity after ∧ ¬ (∀ t, appearance t → substance t) := by
  have prior := Lombard.the_enduring_appearance_after_consecration_does_not_make_bread_and_body_contemporaneous_substances before after substance appearance body original sign presence change
  exact ⟨reading _ sign,prior.2⟩

/-- III.75.2, s. c.. The text quoted under Ambrose is close to Paschasius Radbertus, who affirms the bread-and-wine appearance with the identity of the gift. The Master’s Paschasian reading distinguishes the outward figure and interior truth of one action. -/
theorem an_outward_bread_figure_and_a_true_interior_gift_can_be_predicated_of_the_same_eucharistic_action
    {R : Type}
    (rite : R)
    (outward bySpirit figure trueGift : R → Prop)
    (seen : outward rite)
    (agency : bySpirit rite)
    (outwardRule : ∀ r, outward r → figure r)
    (truthRule : ∀ r, bySpirit r → trueGift r) :
    (figure rite ∧ trueGift rite) ∧ ¬ (∀ r, figure r → ¬ trueGift r) := Lombard.the_interior_truth_and_the_outward_figure_of_one_eucharistic_action_can_coexist_on_radbertuss_account rite outward bySpirit figure trueGift seen agency outwardRule truthRule

/-- III.75.2, co.. The respondeo gives three difficulties with local arrival. Here continued heavenly presence excludes departure, after which the earlier two-alternative result yields conversion and the cessation of bread substance. -/
theorem continued_presence_in_heaven_rules_out_the_local_arrival_branch_and_leaves_conversion
    {E : Type}
    (altar : E)
    (begins moves converts remains leavesHeaven : E → Prop)
    (institution : begins altar)
    (alternatives : ∀ e, begins e → moves e ∨ converts e)
    (travel : ∀ e, moves e → leavesHeaven e)
    (heavenly : ¬ leavesHeaven altar)
    (terminus : ∀ e, converts e → ¬ remains e) :
    converts altar ∧ ¬ remains altar := by
  have noMove : ¬ moves altar := fun h => heavenly (travel _ h)
  exact Aquinas.Tertia.new_presence_without_local_arrival_requires_conversion_under_the_given_alternatives E altar begins moves converts remains institution alternatives noMove terminus

/-- III.75.3, arg. 1. The objection argues from the corporeal need for place. Only an additional exhaustive division yields annihilation or resolution rather than conversion. -/
theorem the_absence_of_any_place_for_bread_implies_it_no_longer_exists_as_bread_but_the_proposed_two_options_need_an_exhaustive_rule
    {P : Type}
    (located : P → Prop)
    (persists annihilated resolved : Prop)
    (noPlace : ∀ p, ¬ located p)
    (embodiment : persists → ∃ p, located p)
    (onlyOptions : ¬ persists → annihilated ∨ resolved) :
    ¬ persists ∧ (annihilated ∨ resolved) := by
  have noBread : ¬ persists := fun h => (embodiment h).elim (fun p place => noPlace p place)
  exact ⟨noBread,onlyOptions noBread⟩

/-- III.75.3, ad 1. Air becoming fire is Aquinas’s analogy. Absence of the former kind after a change underdetermines whether anything positive was produced. -/
theorem loss_of_the_original_kind_at_every_location_is_compatible_with_a_positive_result_of_change
    {E : Type}
    (change : E)
    (formerKindPersists positiveTerm annihilated : E → Prop)
    (loss : ¬ formerKindPersists change)
    (fire : positiveTerm change)
    (emptyTerm : ∀ e, annihilated e → ¬ positiveTerm e) :
    ¬ formerKindPersists change ∧ ¬ annihilated change ∧ ¬ (∀ e, ¬ formerKindPersists e → annihilated e) := by
  have survives : ¬ annihilated change := fun h => emptyTerm _ h fire
  exact ⟨loss,survives,fun ruleGiven => survives (ruleGiven _ loss)⟩

/-- III.75.3, arg. 2. When air becomes fire, the old form remains at most in the potentiality of a subject. The objection assumes the eucharistic change has this formal structure. -/
theorem ordinary_succession_of_forms_in_matter_reaches_this_change_only_if_it_is_of_the_same_kind
    {E : Type}
    (altar : E)
    (ordinaryFormalChange retainedPotentially : E → Prop)
    (analogy : ordinaryFormalChange altar)
    (naturalRule : ∀ e, ordinaryFormalChange e → retainedPotentially e) :
    retainedPotentially altar := naturalRule _ analogy

/-- III.75.3, ad 2. For ordinary formal change a subject survives the succession of forms. Aquinas treats the entire bread substance as converted. The distinction limits the ordinary potentiality analogy. -/
theorem successive_forms_in_a_common_subject_cannot_cover_a_change_that_lacks_such_a_subject
    {E : Type}
    (altar : E)
    (formSuccession commonSubject wholeConversion : E → Prop)
    (conversion : wholeConversion altar)
    (scope : ∀ e, wholeConversion e → ¬ commonSubject e)
    (formal : ∀ e, formSuccession e → commonSubject e) :
    wholeConversion altar ∧ ¬ formSuccession altar := ⟨conversion,fun h => scope _ conversion (formal _ h)⟩

/-- III.75.3, arg. 3. The subject of the objection’s negation is the bread substance after consecration. Equating negation of its persistence with a change into nothing supplies the distinct premise. -/
theorem excluded_middle_on_the_former_bread_does_not_itself_say_whether_the_change_has_a_positive_terminus
    (breadPersists annihilated : Prop)
    (negation : ¬ breadPersists)
    (identification : ¬ breadPersists → annihilated) :
    annihilated := identification negation

/-- III.75.3, ad 3. Aquinas distinguishes what ceased from that into which it was converted. The latter exists. The article’s earlier result concerning a positive terminus excludes annihilation on that definition. -/
theorem the_positive_terminus_of_the_conversion_excludes_annihilation_even_when_the_former_bread_no_longer_exists
    {E : Type}
    (change : E)
    (converted annihilated positiveTerm breadPersists : E → Prop)
    (institution : converted change)
    (terminus : ∀ e, converted e → positiveTerm e)
    (noTerm : ∀ e, annihilated e → ¬ positiveTerm e)
    (loss : ¬ breadPersists change) :
    (¬ breadPersists change ∧ positiveTerm change) ∧ ¬ annihilated change := ⟨⟨loss,terminus _ institution⟩,Aquinas.Tertia.conversion_into_a_positive_terminus_excludes_simple_annihilation E change converted annihilated positiveTerm institution terminus noTerm⟩

/-- III.75.3, s. c.. Question 21 of the Eighty-three Questions concerns God as source of being and the cause of deficiency. Aquinas applies the principle to a sacrament effected by divine power. -/
theorem augustines_account_of_divine_causation_is_applied_to_rule_out_an_act_terminating_in_nonbeing
    {E : Type}
    (rite : E)
    (divineAct tendencyToNonbeing annihilates : E → Prop)
    (institution : divineAct rite)
    (beingRule : ∀ e, divineAct e → ¬ tendencyToNonbeing e)
    (analysis : ∀ e, annihilates e → tendencyToNonbeing e) :
    ¬ annihilates rite := fun h => beingRule _ institution (analysis _ h)

/-- III.75.3, co.. Aquinas argues that the bread persists before completion and Christ’s body is there at completion. His exclusion of a separate moment for liberated underlying elements follows if each moment is one of these and neither allows an intervening state. -/
theorem the_absence_of_an_intermediate_state_blocks_a_resolution_into_elements_between_bread_and_body
    {T : Type}
    (earlier complete bread body intermediate : T → Prop)
    (division : ∀ t, earlier t ∨ complete t)
    (before : ∀ t, earlier t → bread t)
    (after : ∀ t, complete t → body t)
    (exclusive : ∀ t, intermediate t → ¬ bread t ∧ ¬ body t) :
    ¬ (∃ t, intermediate t) := by
  intro possible
  obtain ⟨t,h⟩ := possible
  exact (division t).elim (fun a => (exclusive _ h).1 (before _ a)) (fun a => (exclusive _ h).2 (after _ a))

end Aquinas.TheBeginningsOfPresenceAndTheLimitsOfAnnihilation
