import Scholasticism.Lombard.FractionSacrificeAndMinisterArguments
import Scholasticism.Aquinas.TheNecessaryUnityAndTheChildBeforeTheFirstCommunion

namespace Aquinas.TheNamesTheSupperAndTheThreeRespectsOfPrefiguration

/-- III.73.4, arg. 1. The objection takes names to correspond to things. To infer that a single sacrament cannot have distinct names requires each name with that referent to be the same name. -/
theorem one_referent_forces_one_name_only_if_naming_is_injective
    {N R : Type}
    (communion sacrifice : N)
    (rite : R)
    (names : N → R)
    (first : names communion = rite)
    (second : names sacrifice = rite)
    (uniqueness : ∀ x y, names x = names y → x = y) :
    communion = sacrifice := uniqueness _ _ (first.trans second.symm)

/-- III.73.4, ad 1. When property and referent play separate roles, distinct grounds of naming can belong to a single sacrament. Aquinas applies this principle to the several eucharistic names. -/
theorem different_effects_can_ground_two_names_for_one_and_the_same_rite
    {N R F : Type}
    (communion viaticum : N)
    (rite : R)
    (names : N → R)
    (ground : N → F)
    (first : names communion = rite)
    (second : names viaticum = rite)
    (meanings : ground communion ≠ ground viaticum) :
    names communion = names viaticum ∧ communion ≠ viaticum := ⟨first.trans second.symm,fun h => meanings (congrArg ground h)⟩

/-- III.73.4, arg. 2. Giving grace, assisting pilgrims and enabling communion enter the objection as features common to other rites. Another instance defeats their use as an exclusive description. -/
theorem a_property_common_to_another_rite_cannot_uniquely_identify_the_eucharist
    {R : Type}
    (eucharist other : R)
    (grantsGrace : R → Prop)
    (different : other ≠ eucharist)
    (common : grantsGrace eucharist ∧ grantsGrace other) :
    ¬ (∀ r, grantsGrace r → r = eucharist) := fun h => different (h _ common.2)

/-- III.73.4, ad 2. Aquinas allows a common feature to furnish an eminent name. In Lombard IV.8 the receiver obtains both a grace-effect and Christ its source. That second respect gives content to the special naming. -/
theorem the_title_good_grace_can_belong_eminently_to_the_rite_in_which_the_source_of_grace_is_received
    {G : Type}
    (increase christ : G)
    (received graceEffect sourceOfGrace : G → Prop)
    (first : received increase)
    (gift : graceEffect increase)
    (second : received christ)
    (source : sourceOfGrace christ)
    (boundary : ∀ g, sourceOfGrace g → ¬ graceEffect g) :
    increase ≠ christ ∧ (∃ x, received x ∧ graceEffect x) ∧ ¬ (∀ x, received x → graceEffect x) := Lombard.receiving_the_source_of_grace_as_well_as_its_increase_exceeds_an_effect_only_account increase christ received graceEffect sourceOfGrace first gift second source boundary

/-- III.73.4, arg. 3. The objection grants the equivalence of hostia and sacrificium in the relevant respect. The reply distinguishes the basis of each predication. -/
theorem an_objection_to_the_title_sacrifice_extends_to_victim_if_the_two_titles_have_identical_warrants
    {R : Type}
    (rite : R)
    (rightlySacrifice rightlyVictim : R → Prop)
    (challenge : ¬ rightlySacrifice rite)
    (sameGround : ∀ r, rightlyVictim r → rightlySacrifice r) :
    ¬ rightlyVictim rite := fun h => challenge (sameGround _ h)

/-- III.73.4, ad 3. Aquinas grounds sacrifice in representation of the Passion and victim in the presence of the one offered. Ephesians 5:2 supplies the latter title. The two predicates of the same rite thus have separately identifiable grounds. -/
theorem the_term_sacrifice_can_name_a_represented_event_while_victim_names_the_christ_contained
    {R E P : Type}
    (rite : R)
    (passion : E)
    (christ : P)
    (represents : R → E → Prop)
    (contains : R → P → Prop)
    (offered : P → Prop)
    (calledSacrifice calledVictim : R → Prop)
    (memorial : represents rite passion)
    (presence : contains rite christ)
    (oblation : offered christ)
    (namingEvent : ∀ r, represents r passion → calledSacrifice r)
    (namingPerson : ∀ r p, contains r p → offered p → calledVictim r) :
    calledSacrifice rite ∧ calledVictim rite := ⟨namingEvent _ memorial,namingPerson _ _ presence oblation⟩

/-- III.73.4, s. c.. The counterauthority is usage by the faithful. This reconstruction makes clear that uptake and theological warrant are connected by a normative premise. -/
theorem several_customary_names_have_a_positive_warrant_on_the_premise_assigning_authority_to_the_faithfuls_usage
    {N : Type}
    (communion viaticum : N)
    (used warranted : N → Prop)
    (practice : used communion ∧ used viaticum)
    (authority : ∀ n, used n → warranted n) :
    warranted communion ∧ warranted viaticum := ⟨authority _ practice.1,authority _ practice.2⟩

/-- III.73.5, arg. 1. The objection appeals to being nourished by what we are made of. Only a source that individuated the entire act of receiving it would make generation and nourishment the same rite. -/
theorem aristotles_identity_of_the_nourishing_and_constitutive_source_reaches_identity_of_rites_only_under_a_further_rule
    {R S : Type}
    (baptism eucharist : R)
    (source : R → S)
    (identityOfSource : source baptism = source eucharist)
    (identifies : ∀ x y, source x = source y → x = y) :
    baptism = eucharist := identifies _ _ identityOfSource

/-- III.73.5, ad 1. Aquinas distinguishes coming to be through generation from receiving through eating. This answers the material identity claim by indexing identity to its proper respect. -/
theorem regeneration_and_nourishment_can_share_christ_as_source_while_differing_in_the_mode_of_reception
    {R S M : Type}
    (baptism eucharist : R)
    (christ : S)
    (source : R → S)
    (mode : R → M)
    (first : source baptism = christ)
    (next : source eucharist = christ)
    (acquisition : mode baptism ≠ mode eucharist) :
    source baptism = source eucharist ∧ baptism ≠ eucharist := ⟨first.trans next.symm,fun h => acquisition (congrArg mode h)⟩

/-- III.73.5, arg. 2. The objection extends from the timeless scope of the head’s relation to the institution date. The disputed premise requires the same mode of mediation for all members throughout history. -/
theorem christs_headship_over_the_fathers_implies_an_earlier_eucharist_only_if_headship_requires_contemporaneous_sacramental_presence
    {T : Type}
    (fathers : T)
    (hasMembers riteInstituted : T → Prop)
    (headship : hasMembers fathers)
    (temporalRule : ∀ t, hasMembers t → riteInstituted t) :
    riteInstituted fathers := temporalRule _ headship

/-- III.73.5, ad 2. The earlier signs have predictive reference to the Passion. The Eucharist’s contained reality supplies a more demanding temporal condition, and so divine headship does not date its institution before the incarnation. -/
theorem a_figure_of_the_future_passion_can_precede_the_incarnation_although_a_sacrament_containing_the_incarnate_one_cannot
    {T : Type}
    (early : T)
    (prefigures incarnate containsIncarnate : T → Prop)
    (figure : prefigures early)
    (timing : ¬ incarnate early)
    (presence : ∀ t, containsIncarnate t → incarnate t) :
    (prefigures early ∧ ¬ containsIncarnate early) ∧ ¬ (∀ t, prefigures t → containsIncarnate t) := by
  have absent : ¬ containsIncarnate early := fun h => timing (presence _ h)
  exact ⟨⟨figure,absent⟩,fun h => absent (h _ figure)⟩

/-- III.73.5, arg. 3. The objection imposes on the original institution the temporal condition appropriate to subsequent commemorations. The Passion was still future at the Supper. -/
theorem a_past_reference_would_make_the_supper_too_early_if_institution_itself_had_to_be_a_recollection
    {T : Type}
    (supper : T)
    (eventPast mayRecall mayInstitute : T → Prop)
    (future : ¬ eventPast supper)
    (memoryRule : ∀ t, mayRecall t → eventPast t)
    (identification : ∀ t, mayInstitute t → mayRecall t) :
    ¬ mayInstitute supper := fun h => future (memoryRule _ (identification _ h))

/-- III.73.5, ad 3. Aquinas distinguishes the time of the direction from the time of future observance. A pastness condition applying to each memorial act need not apply to the original command. -/
theorem an_instruction_at_the_supper_can_appoint_a_later_memorial_of_an_event_still_future_at_its_institution
    {T : Type}
    (supper later : T)
    (instituted commemorates passionPast : T → Prop)
    (command : instituted supper)
    (future : ¬ passionPast supper)
    (laterUse : commemorates later)
    (memory : ∀ t, commemorates t → passionPast t) :
    (instituted supper ∧ ¬ commemorates supper) ∧ passionPast later := ⟨⟨command,fun h => future (memory _ h)⟩,memory _ laterUse⟩

/-- III.73.5, arg. 4. The objection dates baptism’s institution from the commission in Matthew 28 and gives baptism priority in reception. A rule transferring this priority to first institution does the remaining work. -/
theorem a_postresurrection_first_institution_of_baptism_creates_the_chronological_objection_only_if_reception_order_controls_institution_order
    {T : Type}
    (supper : T)
    (baptismInstituted eucharistInstituted : T → Prop)
    (date : ¬ baptismInstituted supper)
    (transfer : ∀ t, eucharistInstituted t → baptismInstituted t) :
    ¬ eucharistInstituted supper := fun h => date (transfer _ h)

/-- III.73.5, ad 4. Aquinas first distinguishes the order of intention from the order of reception. He offers the further reply that baptism had already been instituted at the Jordan, appealing to early practice in John 3. III.66.2 supplies the distinction between the early practice and the universal precept. -/
theorem practice_in_judea_supplies_the_second_reply_to_dating_first_institution_from_the_resurrection_commission
    {T : Type}
    (judea commission : T)
    (practiced binding : T → Prop)
    (early : practiced judea)
    (oldFigures : ¬ binding judea)
    (universal : binding commission) :
    (practiced judea ∧ binding commission) ∧ ¬ (∀ t, practiced t → binding t) := Aquinas.BaptismAsAppliedWashingAndItsInstitution.early_practice_and_the_later_precept_for_all_nations_can_be_true_of_one_rite judea commission practiced binding early oldFigures universal

/-- III.73.5, s. c.. The witnesses’ evaluation in Mark 7:37 is applied generally to Christ’s acts. Under that interpretive generalization, the institution at supper has the predicates of a deed of Christ and a fitting one. -/
theorem the_dating_of_the_institution_has_positive_warrant_if_mark_sevens_evaluation_applies_to_this_deed_of_christ
    {A : Type}
    (institution : A)
    (doneByChrist fitting : A → Prop)
    (event : doneByChrist institution)
    (mark : ∀ a, doneByChrist a → fitting a) :
    ∃ a, doneByChrist a ∧ fitting a := ⟨institution,event,mark _ event⟩

/-- III.73.5, co.. The passage cited under Eusebius, also in Lombard IV.8 c.3, joins bodily departure, continuing sacramental worship and one offering. The conclusion distinguishes repetition of memorial occasions from multiplication of what they commemorate. -/
theorem repeated_sacramental_commemoration_after_the_departure_can_be_directed_to_one_once_offered_christ
    {M E : Type}
    (first later : M)
    (passion : E)
    (represents : M → E)
    (distinct : first ≠ later)
    (prior : represents first = passion)
    (subsequent : represents later = passion) :
    ¬ (∀ x y, represents x = represents y → x = y) := Lombard.repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations first later passion represents distinct prior subsequent

/-- III.73.6, arg. 1. The objector gives Melchizedek precedence on the ground that Christ’s priesthood is named after his order. Its claim of unqualified precedence needs that kind of likeness to be the decisive standard. -/
theorem a_figure_supplying_bread_and_wine_can_be_primary_if_express_likeness_of_materials_sets_the_standard
    {F : Type}
    (melchizedek : F)
    (resemblesMatter suppliesTitle foremost : F → Prop)
    (offering : resemblesMatter melchizedek)
    (naming : suppliesTitle melchizedek)
    (standard : ∀ x, resemblesMatter x → suppliesTitle x → foremost x) :
    foremost melchizedek := standard _ offering naming

/-- III.73.6, arg. 2. Lombard IV.8 c.2 and the objection identify the sea with baptism and manna with the later food. The chronology supports this one comparison. It leaves the Paschal lamb’s other similarities for separate evaluation. -/
theorem the_sea_followed_by_manna_furnishes_a_sequence_figure_matching_baptism_before_eucharistic_food
    {S : Type}
    (crossing manna baptism meal : S)
    (prefigures : S → S)
    (before : S → S → Prop)
    (exodus : before crossing manna)
    (interpretation : ∀ a b, before a b → before (prefigures a) (prefigures b))
    (sea : prefigures crossing = baptism)
    (gift : prefigures manna = meal) :
    before baptism meal := Lombard.the_order_of_sea_and_manna_supports_the_order_of_regeneration_and_eucharistic_food crossing manna baptism meal prefigures before exodus interpretation sea gift

/-- III.73.6, arg. 3. The objector uses Hebrews 9 concerning the annual entrance with blood. To make that figure foremost overall, it additionally gives the final entry decisive priority over other comparisons. -/
theorem the_high_priests_entry_into_the_sanctuary_can_rank_first_when_the_sole_comparison_is_entry_into_heaven
    {F : Type}
    (expiation : F)
    (depictsEntry comparisonForemost foremostOverall : F → Prop)
    (sanctuary : depictsEntry expiation)
    (reading : ∀ f, depictsEntry f → comparisonForemost f)
    (standard : ∀ f, comparisonForemost f → foremostOverall f) :
    foremostOverall expiation := standard _ (reading _ sanctuary)

/-- III.73.6, s. c.. Aquinas quotes both Christ our Passover sacrificed and the exhortation to feast in sincerity and truth. The interpretation connects the victim and the community’s feast through that Paschal reference. -/
theorem pauls_identification_of_christ_as_passover_grounds_the_transition_from_immolation_to_the_eating_of_the_feast
    {F : Type}
    (passover : F)
    (indicatesChrist warrantsFeast : F → Prop)
    (paul : indicatesChrist passover)
    (exhortation : ∀ f, indicatesChrist f → warrantsFeast f) :
    indicatesChrist passover ∧ warrantsFeast passover := ⟨paul,exhortation _ paul⟩

/-- III.73.6, co.. Exodus 12 supplies unleavened bread, the lamb’s immolation, and rescue through its blood. These cover material sign, the sacrifice, and deliverance. Melchizedek and the manna receive special priority in particular respects. The proof leaves their further possible correspondences open. -/
theorem a_figure_can_be_foremost_in_coverage_without_being_foremost_in_each_individual_respect
    {F : Type}
    (lamb breadOffer manna : F)
    (sign sacrifice effect : F → Prop)
    (preferredMaterial preferredEffect : F → F → Prop)
    (bread : sign lamb)
    (slain : sacrifice lamb)
    (rescue : effect lamb)
    (melchizedek : preferredMaterial breadOffer lamb)
    (desert : preferredEffect manna lamb) :
    (sign lamb ∧ sacrifice lamb ∧ effect lamb) ∧ (∃ f, preferredMaterial f lamb) ∧ (∃ f, preferredEffect f lamb) ∧ ¬ (∀ f, ¬ preferredMaterial f lamb) := ⟨⟨bread,slain,rescue⟩,⟨breadOffer,melchizedek⟩,⟨manna,desert⟩,fun h => h _ melchizedek⟩

end Aquinas.TheNamesTheSupperAndTheThreeRespectsOfPrefiguration
