import Scholasticism.Aquinas.OneWashingItsModesAndItsNonrepetition

namespace Aquinas.SolemnityAndTheCausesOfTheBaptismalEffect

/-- III.66.10, arg. 1. The objection cites Chrysostom on Christ’s touch sanctifying water. To infer the priority of Epiphany as the day of solemn administration it needs to identify the fitting liturgical occasion with the anniversary of that event alone. -/
theorem the_epiphany_anniversary_would_determine_solemn_celebration_if_the_date_of_material_consecration_alone_fixed_its_date
    {D : Type}
    (epiphany : D)
    (marksJordan solemnDay : D → Prop)
    (jordan : marksJordan epiphany)
    (calendarRule : ∀ d, marksJordan d → solemnDay d) :
    solemnDay epiphany := calendarRule _ jordan

/-- III.66.10, ad 1. Aquinas distinguishes the baptism of John received by Christ from the baptism given to the faithful. Romans 6 connects the latter to Christ’s death, and John 3 connects it to the Spirit. Easter and Pentecost can accordingly be read as answering different grounds of solemnity. -/
theorem the_paschal_and_pentecostal_vigils_can_both_fit_from_the_two_sources_of_baptismal_efficacy
    {D : Type}
    (pascha pentecost : D)
    (marksPassion marksSpirit fitting : D → Prop)
    (paschal : marksPassion pascha)
    (pentecostal : marksSpirit pentecost)
    (commemorates : ∀ d, marksPassion d ∨ marksSpirit d → fitting d) :
    fitting pascha ∧ fitting pentecost := ⟨commemorates _ (Or.inl paschal),commemorates _ (Or.inr pentecostal)⟩

/-- III.66.10, arg. 2. The objection counts the use of oil together with that of water. Its conclusion treats ceremonial uses as if each supplied a constitutive material. That is the extension questioned in the reply. -/
theorem anointing_would_introduce_a_second_constitutive_material_if_every_substance_used_in_a_solemn_rite_were_essential
    {M : Type}
    (water oil : M)
    (used constitutive : M → Prop)
    (practice : used water ∧ used oil)
    (allMaterial : ∀ m, used m → constitutive m)
    (difference : water ≠ oil) :
    constitutive water ∧ constitutive oil ∧ water ≠ oil := ⟨allMaterial _ practice.1,allMaterial _ practice.2,difference⟩

/-- III.66.10, ad 2. Aquinas relates the interpretations of the anointings to Ambrose, Innocent and Rabanus. They concern preparation in faith and conduct, participation in the kingdom and readiness to answer for one’s faith. Their significative work fits the claim that the rites are solemn while water is essential. -/
theorem oil_can_signify_an_effect_or_disposition_without_being_a_second_essential_material
    {M : Type}
    (water oil : M)
    (signifies essential : M → Prop)
    (washing : essential water)
    (unction : signifies oil ∧ ¬ essential oil) :
    water ≠ oil ∧ ¬ (∀ x, signifies x → essential x) := ⟨fun eqn => unction.2 (eqn ▸ washing),fun all => unction.2 (all _ unction.1)⟩

/-- III.66.10, arg. 3. The objection recalls the Pauline removal of differences of people in Christ. An inference against the garment would follow if its religious function were to establish such a difference. The reply instead assigns a signification to it. -/
theorem equality_in_christ_would_exclude_the_white_garment_only_if_its_role_were_to_confer_an_unequal_standing
    {M : Type}
    (garment : M)
    (establishesRank appropriate : M → Prop)
    (equalityGiven : ¬ establishesRank garment)
    (reading : ∀ g, appropriate g → establishesRank g) :
    ¬ appropriate garment := fun h => equalityGiven (reading _ h)

/-- III.66.10, ad 3. Aquinas relates white clothing to the future resurrection and to the new life of Romans 6. Wearing a sign on that occasion does not imply a lasting clothing restriction. -/
theorem the_white_garment_can_signify_a_common_hope_and_duty_without_restricting_what_a_baptized_person_may_wear
    {P : Type}
    (recipient : P)
    (receivesGarment permitsOther calledToNewLife : P → Prop)
    (occasion : receivesGarment recipient ∧ permitsOther recipient)
    (meaning : ∀ p, receivesGarment p → calledToNewLife p) :
    calledToNewLife recipient ∧ ¬ (∀ p, receivesGarment p → ¬ permitsOther p) := ⟨meaning _ occasion.1,fun all => all _ occasion.1 occasion.2⟩

/-- III.66.10, arg. 4. The objection argues from possible celebration without solemn observances to their superfluity. That deduction presupposes that necessity for validity exhausts the purposes of the rite. -/
theorem being_dispensable_for_validity_would_imply_a_superfluous_observance_only_if_solemnity_had_no_other_end
    {R : Type}
    (custom : R)
    (essential superfluous : R → Prop)
    (omissible : ¬ essential custom)
    (dichotomy : ∀ x, essential x ∨ superfluous x) :
    superfluous custom := (dichotomy custom).elim (fun h => (omissible h).elim) id

/-- III.66.10, ad 4. Aquinas distinguishes the sacrament’s being from its good celebration. Its determination identifies instruction, the stirring of devotion and protection from impediments as ends. An instructive observance illustrates this distinction. -/
theorem a_solemnity_that_teaches_can_aid_the_good_celebration_of_the_rite_without_being_required_for_its_validity
    {R : Type}
    (custom : R)
    (instructive essential superfluous : R → Prop)
    (signGiven : instructive custom ∧ ¬ essential custom)
    (purpose : ∀ x, instructive x → ¬ superfluous x) :
    (¬ essential custom ∧ ¬ superfluous custom) ∧ ¬ (∀ x, ¬ essential x → superfluous x) := by
  have useful := purpose _ signGiven.1
  exact ⟨⟨signGiven.2,useful⟩,fun all => useful (all _ signGiven.2)⟩

/-- III.66.10, s. c.. The contrary argument takes the governance of the Church by the Spirit as a revealed premise. It also takes the solemn observance as falling within that guidance. A deduction about its order depends on those theological assumptions. -/
theorem the_contrary_argument_infers_order_in_the_received_observance_from_the_churchs_direction_by_the_spirit
    {R : Type}
    (practice : R)
    (governedBySpirit disordered : R → Prop)
    (ecclesial : governedBySpirit practice)
    (premise : ∀ r, governedBySpirit r → ¬ disordered r) :
    ¬ disordered practice := premise _ ecclesial

/-- III.66.11, arg. 1. The objection repeats the confession of Ephesians 4. If everything called baptism were a sacrament in one sense, the unity claim would exclude counting three distinct rites. The reply qualifies the sense in which the other two are named. -/
theorem the_unity_of_baptism_excludes_three_only_if_all_three_are_counted_as_distinct_sacramental_signs
    {M : Type}
    (water spirit : M)
    (calledBaptism sacramentalSign : M → Prop)
    (names : calledBaptism water ∧ calledBaptism spirit)
    (oneSign : ∀ x y, sacramentalSign x → sacramentalSign y → x = y)
    (univocal : ∀ x, calledBaptism x → sacramentalSign x) :
    water = spirit := oneSign _ _ (univocal _ names.1) (univocal _ names.2)

/-- III.66.11, ad 1. Aquinas locates both the Passion and the Spirit among the sources of the one water baptism’s efficacy. The two additional uses of the name refer to the power of those sources. Distinct sources of one rite defeat the attempt to count rites by counting sources. -/
theorem the_one_water_rite_can_depend_on_two_sources_without_becoming_two_rites
    {R C : Type}
    (water : R)
    (passion spirit : C)
    (fromSource : R → C → Prop)
    (powers : fromSource water passion ∧ fromSource water spirit)
    (distinct : passion ≠ spirit) :
    ¬ (∀ r x y, fromSource r x → fromSource r y → x = y) := fun all => distinct (all _ _ _ powers.1 powers.2)

/-- III.66.11, arg. 2. The objection concedes that only water baptism has the character of a sacrament. If a name may be used only where the formal definition of a sacrament applies, the two other uses would be excluded. -/
theorem restricting_baptism_to_sacraments_in_the_proper_sense_excludes_a_broader_use_of_the_name_by_effect
    {M : Type}
    (desire : M)
    (sacrament bearsName : M → Prop)
    (difference : ¬ sacrament desire)
    (restricted : ∀ x, bearsName x → sacrament x) :
    ¬ bearsName desire := fun h => difference (restricted _ h)

/-- III.66.11, ad 2. Aquinas relies on his definition of a sacrament as a sign. The other modes agree in effect, while lacking this sacramental relation as outward signs. The proof exhibits a counterexample to classifying by effect alone. -/
theorem sharing_the_effect_of_water_baptism_can_ground_the_name_without_conferring_the_status_of_a_sacrament
    {M : Type}
    (desire : M)
    (sharesEffect outwardSign sacrament : M → Prop)
    (caseGiven : sharesEffect desire ∧ ¬ outwardSign desire)
    (definitionGiven : ∀ x, sacrament x → outwardSign x) :
    ¬ sacrament desire ∧ ¬ (∀ x, sharesEffect x → sacrament x) := by
  have outside : ¬ sacrament desire := fun h => caseGiven.2 (definitionGiven _ h)
  exact ⟨outside,fun all => outside (all _ caseGiven.1)⟩

/-- III.66.11, arg. 3. Damascene applies the name to additional cases. To refute the threefold division by counting more examples, the examples must fall within the very classification of the modes in which the effect is received. -/
theorem the_longer_damascene_list_would_invalidate_the_threefold_division_only_if_both_lists_classified_the_same_things
    {M : Type}
    (flood : M)
    (calledBaptism withinDivision listed : M → Prop)
    (named : calledBaptism flood)
    (beyondThree : ¬ listed flood)
    (commonScope : ∀ x, calledBaptism x → withinDivision x) :
    ¬ (∀ x, withinDivision x → listed x) := fun all => beyondThree (all _ (commonScope _ named))

/-- III.66.11, ad 3. The Flood is read in 1 Peter 3 through those saved in the ark. Aquinas distinguishes liberation at the Red Sea, purifications of the older law and the preparatory rite of John. These diverse relations explain the wider list of Damascene. -/
theorem a_figure_of_baptism_can_bear_its_name_even_when_it_falls_outside_the_division_of_modes_that_give_its_effect
    {M : Type}
    (flood : M)
    (prefigures bearsName givesEffect : M → Prop)
    (figure : prefigures flood ∧ ¬ givesEffect flood)
    (scripturalUse : ∀ m, prefigures m → bearsName m) :
    bearsName flood ∧ ¬ (∀ m, bearsName m → givesEffect m) := by
  have named := scripturalUse _ figure.1
  exact ⟨named,fun all => figure.2 (all _ named)⟩

/-- III.66.11, s. c.. The gloss names water, penance and blood under the plural of Hebrews 6. The naming is compatible with Aquinas’s further classification by outward sign and by effect. -/
theorem the_gloss_on_the_plural_in_hebrews_six_names_three_without_asserting_three_distinct_outward_signs
    {M : Type}
    (water penance blood : M)
    (glossNames : M → Prop)
    (gloss : glossNames water ∧ glossNames penance ∧ glossNames blood)
    (different : water ≠ blood) :
    ∃ x y, glossNames x ∧ glossNames y ∧ x ≠ y := ⟨water,blood,gloss.1,gloss.2.2,different⟩

/-- III.66.11, co.. Augustine On Baptism IV.22.29 distinguishes suffering for Christ from faith and conversion when circumstances prevent the celebration. The Master in IV.4 quotes the passage and records Augustine’s later qualification about the thief. His native result supplies the inference about the giver’s freedom. The dependence of the ordinary rite on the Spirit remains a premise of Aquinas’s account. -/
theorem augustines_case_of_conversion_under_necessity_allows_the_effect_of_the_instituted_means_to_be_received_without_water
    {P : Type}
    (catechumen : P)
    (water willing unable grace : P → Prop)
    (instituted : Prop)
    (ordinance : instituted)
    (desire : willing catechumen)
    (prevented : unable catechumen)
    (gift : ∀ p, willing p → unable p → grace p)
    (absence : ∀ p, unable p → ¬ water p) :
    instituted ∧ ¬ (∀ p, grace p → water p) := Lombard.necessity_and_the_desire_for_baptism_instantiate_the_freedom_of_the_giver catechumen water willing unable grace instituted ordinance desire prevented gift absence

/-- III.66.12, arg. 1. Water baptism gives the character which the other does not imprint. The claimed judgment follows within that comparison. Extending it to every kind of excellence requires more than that difference. -/
theorem superiority_of_water_baptism_in_imprinting_character_would_decide_every_comparison_only_if_character_were_the_sole_criterion
    {M : Type}
    (water blood : M)
    (imprints : M → Prop)
    (superiorByMark : M → M → Prop)
    (distinction : imprints water ∧ ¬ imprints blood)
    (ranking : ∀ x y, imprints x → ¬ imprints y → superiorByMark x y) :
    superiorByMark water blood := ranking _ _ distinction.1 distinction.2

/-- III.66.12, ad 1. Aquinas calls character both sign and reality. The rank being judged in this comparison is the baptismal effect. Different rankings remain coherent when their respective criteria are kept explicit. -/
theorem a_priority_under_the_aspect_of_sacramental_character_does_not_reverse_a_priority_under_the_aspect_of_effect
    {M : Type}
    (water blood : M)
    (superiorInMark superiorInEffect : M → M → Prop)
    (mark : superiorInMark water blood)
    (effectGiven : superiorInEffect blood water)
    (asymmetric : ∀ x y, superiorInEffect x y → ¬ superiorInEffect y x) :
    superiorInMark water blood ∧ ¬ superiorInEffect water blood := ⟨mark,asymmetric _ _ effectGiven⟩

/-- III.66.12, arg. 2. First Corinthians 13 is the theological premise concerning charity. The objection adds that some are saved without martyrdom. Its premises give the asymmetry of the condition, while its attempted conclusion about rank requires a further comparison. -/
theorem the_need_for_charity_and_the_possibility_of_salvation_without_martyrdom_give_a_one_way_condition
    {P : Type}
    (witness : P)
    (blood charity : P → Prop)
    (paul : ∀ p, blood p → charity p)
    (other : charity witness ∧ ¬ blood witness) :
    (∀ p, blood p → charity p) ∧ ¬ (∀ p, charity p → blood p) := ⟨paul,fun all => other.2 (all _ other.1)⟩

/-- III.66.12, ad 2. Aquinas understands baptism of blood to include charity. Someone suffering without charity does not instantiate the theological class even though the external suffering is real. The argument qualifies the meaning of the term before the relative rank is assessed. -/
theorem on_aquinass_definition_suffering_without_charity_is_outside_the_class_being_ranked
    {P : Type}
    (caseGiven : P)
    (suffers charity baptismOfBlood : P → Prop)
    (outward : suffers caseGiven ∧ ¬ charity caseGiven)
    (condition : ∀ p, baptismOfBlood p → charity p) :
    (suffers caseGiven ∧ ¬ baptismOfBlood caseGiven) ∧ ¬ (∀ p, suffers p → baptismOfBlood p) := by
  have excluded : ¬ baptismOfBlood caseGiven := fun h => outward.2 (condition _ h)
  exact ⟨⟨outward.1,excluded⟩,fun all => excluded (all _ outward.1)⟩

/-- III.66.12, arg. 3. Hebrews 9 relates the offering of Christ to the Spirit. The objection maps one baptism to the Passion and another to the Spirit, then transfers the priority of causes to a ranking of the modes. The reply rejects exclusive assignment. -/
theorem the_priority_of_the_spirit_would_rank_the_two_modes_by_exclusive_sources_only_if_each_were_assigned_just_one_source
    {C M : Type}
    (spirit passion : C)
    (desire blood : M)
    (higherCause : C → C → Prop)
    (exclusiveSource : M → C → Prop)
    (higherMode : M → M → Prop)
    (hebrews : higherCause spirit passion)
    (assignment : exclusiveSource desire spirit ∧ exclusiveSource blood passion)
    (transfer : ∀ x y a b, exclusiveSource x a → exclusiveSource y b → higherCause a b → higherMode x y) :
    higherMode desire blood := transfer _ _ _ _ assignment.1 assignment.2 hebrews

/-- III.66.12, ad 3. Aquinas assigns both sources to all three modes. At the particular mode the objection assigns solely to the Passion, action of the Spirit supplies the second source. The ranking then concerns how each acts. -/
theorem the_action_of_both_the_spirit_and_the_passion_in_the_same_mode_blocks_an_exclusive_allocation_of_sources
    {C M : Type}
    (spirit passion : C)
    (blood : M)
    (actsIn : C → M → Prop)
    (both : actsIn spirit blood ∧ actsIn passion blood)
    (distinction : spirit ≠ passion) :
    ¬ (∀ c, actsIn c blood → c = passion) := fun all => distinction (all _ both.1)

/-- III.66.12, s. c.. The text received as Augustine to Fortunatus contains parallels also present in Gennadius of Marseille, On Ecclesiastical Dogmas 74. The candidate and the martyr both profess faith while their interlocutors differ. The additional parallels concern water or blood and the Spirit’s reception or indwelling. -/
theorem gennadiuss_parallel_of_candidate_and_martyr_distinguishes_the_setting_of_profession_while_preserving_its_object
    {P A : Type}
    (candidate martyr : P)
    (priest persecutor : A)
    (professesBefore : P → A → Prop)
    (interlocutor : P → A)
    (twoProfessions : professesBefore candidate priest ∧ professesBefore martyr persecutor)
    (settings : interlocutor candidate = priest ∧ interlocutor martyr = persecutor)
    (distinct : priest ≠ persecutor) :
    (professesBefore candidate priest ∧ professesBefore martyr persecutor) ∧ interlocutor candidate ≠ interlocutor martyr := ⟨twoProfessions,fun eqn => distinct (settings.1.symm.trans (eqn.trans settings.2))⟩

end Aquinas.SolemnityAndTheCausesOfTheBaptismalEffect
