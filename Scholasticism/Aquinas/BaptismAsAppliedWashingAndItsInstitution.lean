import Scholasticism.Aquinas.TertiaBaptismalRite
import Scholasticism.Aquinas.TheNumberOfRitesAndTheDifferencesAmongTheirEnds

namespace Aquinas.BaptismAsAppliedWashingAndItsInstitution

/-- III.66.1, arg. 1. Damascene calls baptism regeneration, seal, preservation and illumination. The objection appeals to their persistence. If the name designated only a permanent reality, a passing act of washing could not be identical with its referent. -/
theorem identifying_the_outward_washing_with_a_permanent_effect_conflicts_with_their_different_durations
    {E : Type}
    (washing sealGiven : E)
    (persists : E → Prop)
    (passing : ¬ persists washing)
    (mark : persists sealGiven) :
    washing ≠ sealGiven := fun eqn => passing (eqn ▸ mark)

/-- III.66.1, ad 1. Aquinas reads seal and preservation in relation to character, regeneration and illumination in relation to justification and faith. He explicitly recalls the prior argument for the indelibility of the character. The gift of justification can be lost in a way the mark cannot. -/
theorem the_two_interior_realities_named_by_damascene_differ_in_their_mode_of_persistence
    {E : Type}
    (mark gift : E)
    (priesthood subjectPersists indelible : E → Prop)
    (sourceOfMark : priesthood mark)
    (subject : subjectPersists mark)
    (persistence : ∀ x, priesthood x → subjectPersists x → indelible x)
    (wayfarer : ¬ indelible gift) :
    indelible mark ∧ mark ≠ gift := Aquinas.TheSubjectPersistenceAndExtentOfCharacter.the_characters_derivation_from_the_eternal_priesthood_assigns_persistence_by_a_different_rule_from_grace mark gift priesthood subjectPersists indelible sourceOfMark subject persistence wayfarer

/-- III.66.1, arg. 2. Hugh calls baptism water sanctified through the word. On an exhaustive identity reading, the material and its use must be interchangeable. Given the distinction of water from its use, the exclusion follows. -/
theorem hugh_appears_to_exclude_the_washing_if_his_material_definition_is_read_as_strict_identity
    {E : Type}
    (baptism water washing : E)
    (definitionRead : baptism = water)
    (substanceAndUse : water ≠ washing) :
    baptism ≠ washing := fun eqn => substanceAndUse (definitionRead.symm.trans eqn)

/-- III.66.1, ad 2. Aquinas permits a causal predication when Hugh calls baptism water. A material principle can give an act its name without being that act. This interpretation gives the words a true reading alongside the distinction between washing and water. -/
theorem denomination_from_a_material_cause_permits_hughs_expression_without_identifying_an_act_with_its_matter
    {E : Type}
    (water washing : E)
    (matterOf givesNameTo : E → E → Prop)
    (matter : matterOf water washing)
    (denomination : ∀ x y, matterOf x y → givesNameTo x y)
    (distinction : water ≠ washing) :
    givesNameTo water washing ∧ ¬ (∀ x y, givesNameTo x y → x = y) := ⟨denomination _ _ matter,fun all => distinction (all _ _ (denomination _ _ matter))⟩

/-- III.66.1, arg. 3. Augustine describes a word joined to the element. The objection understands the subject in which the sacrament is completed as the physical element mentioned in the formula. -/
theorem augustines_word_joined_to_an_element_identifies_the_water_as_the_rite_only_with_a_further_assumption_about_its_subject
    {E : Type}
    (water : E)
    (namedElement completedIn : E → Prop)
    (element : namedElement water)
    (transfer : ∀ x, namedElement x → completedIn x) :
    completedIn water := transfer _ element

/-- III.66.1, ad 3. Aquinas interprets Augustine by attending to the words addressed to a recipient. Distinguishing the material used from the personal subject of the effect explains why joining the words to the element describes an application. -/
theorem the_second_person_in_the_baptismal_words_identifies_the_recipient_to_whom_the_water_is_applied
    {E : Type}
    (water recipient : E)
    (addressed subjectOfEffect : E → Prop)
    (secondPerson : addressed recipient)
    (significance : ∀ x, addressed x → subjectOfEffect x)
    (material : ¬ subjectOfEffect water) :
    subjectOfEffect recipient ∧ water ≠ recipient := ⟨significance _ secondPerson,fun eqn => material (eqn ▸ significance _ secondPerson)⟩

/-- III.66.1, s. c.. Sirach describes contact after washing for a dead person and asks what the washing profited. Aquinas treats the two expressions as referring to the same act. The verbal parallel gives evidence about the sense of the word independently of the efficacy of Christian baptism. -/
theorem the_parallel_expressions_in_sirach_thirty_four_allow_baptizing_to_designate_a_washing
    {E : Type}
    (described wash : E)
    (calledBaptized calledWashing : E → Prop)
    (first : calledBaptized described)
    (second : calledWashing wash)
    (sameAct : described = wash) :
    ∃ e, calledBaptized e ∧ calledWashing e := ⟨wash,sameAct ▸ first,second⟩

/-- III.66.1, co.. Aquinas quotes the Master on outward washing under the prescribed words. Lombard IV.3 supplies two washings that use the same water. Only the one with the words satisfies the stated constitution. Aquinas adds the point about causal subjects: the water exercises a passing instrumental power while the person is the subject of sanctification. -/
theorem holding_the_water_fixed_while_the_prescribed_words_vary_locates_the_rite_in_the_application_to_the_person
    {E W : Type}
    (spoken silent : E)
    (liquid : E → W)
    (washed words sacrament : E → Prop)
    (appliedToPerson : E → Prop)
    (sameWater : liquid spoken = liquid silent)
    (twoWashings : washed spoken ∧ washed silent)
    (difference : words spoken ∧ ¬ words silent)
    (constitution : ∀ x, sacrament x ↔ washed x ∧ words x)
    (application : ∀ x, washed x → appliedToPerson x) :
    (sacrament spoken ∧ appliedToPerson spoken) ∧ ¬ (∀ x y, liquid x = liquid y → washed x → washed y → (sacrament x ↔ sacrament y)) := by
  have pair := Lombard.the_same_water_can_be_used_in_a_sacramental_washing_and_in_one_without_the_prescribed_words spoken silent liquid washed words sacrament sameWater twoWashings difference constitution
  exact ⟨⟨pair.1.1,application _ twoWashings.1⟩,pair.2⟩

/-- III.66.2, arg. 1. Romans 6 associates baptism with the death of Christ. The objection uses causal priority to propose a chronological terminus for institution. This inference requires that every exercise of the power presuppose the Passion as a past event. -/
theorem the_priority_of_the_passion_would_rule_out_earlier_baptism_if_every_sacramental_effect_required_the_passion_to_have_already_occurred
    {T : Type}
    (jordan : T)
    (operative passionPast : T → Prop)
    (earlier : ¬ passionPast jordan)
    (chronological : ∀ t, operative t → passionPast t) :
    ¬ operative jordan := fun h => earlier (chronological _ h)

/-- III.66.2, ad 1. Aquinas says the living Christ gave efficacy to baptism and also made his Passion salvific. This permits pre-Passion baptism to prefigure that event and already justify. The earlier rites which figured the Passion alone cannot be classified as already justifying on the same ground. -/
theorem a_figure_of_the_passion_can_already_be_efficacious_where_christ_is_the_present_source_of_its_power
    {R : Type}
    (baptism earlier : R)
    (prefigures receivesPowerFromChrist justifies : R → Prop)
    (earlyRite : prefigures baptism ∧ receivesPowerFromChrist baptism)
    (efficient : ∀ r, receivesPowerFromChrist r → justifies r)
    (merelyFigural : prefigures earlier ∧ ¬ justifies earlier) :
    (prefigures baptism ∧ justifies baptism) ∧ ¬ (∀ r, prefigures r → justifies r) := ⟨⟨earlyRite.1,efficient _ earlyRite.2⟩,fun all => merelyFigural.2 (all _ merelyFigural.1)⟩

/-- III.66.2, arg. 2. The command in Matthew 28 follows the Resurrection. Taking that commission to be the only possible occasion of institution would exclude the Jordan. The text itself gives the date of the commission. -/
theorem identifying_the_date_of_efficacy_with_the_date_of_the_universal_command_yields_a_post_resurrection_institution
    {T : Type}
    (jordan commission : T)
    (instituted : T → Prop)
    (dates : jordan ≠ commission)
    (identification : ∀ t, instituted t → t = commission) :
    ¬ instituted jordan := fun h => dates (identification _ h)

/-- III.66.2, ad 2. Aquinas says people were gradually accustomed to baptism before the Passion while the Jewish legal figures still applied. The risen Christ subsequently addresses all nations. Thus an already practiced rite can precede a precept binding everyone. -/
theorem early_practice_and_the_later_precept_for_all_nations_can_be_true_of_one_rite
    {T : Type}
    (before after : T)
    (practiced globallyBinding : T → Prop)
    (custom : practiced before)
    (oldFigures : ¬ globallyBinding before)
    (commission : globallyBinding after) :
    (practiced before ∧ globallyBinding after) ∧ ¬ (∀ t, practiced t → globallyBinding t) := ⟨⟨custom,commission⟩,fun all => oldFigures (all _ custom)⟩

/-- III.66.2, arg. 3. The objection appeals to the continuing force of circumcision. Given that baptism did not yet oblige everyone, it concludes that baptism had not yet been instituted. It requires a rule from institution to present obligation. -/
theorem the_continued_force_of_circumcision_excludes_prior_institution_only_if_institution_immediately_obliges
    {T : Type}
    (before : T)
    (instituted binds : T → Prop)
    (oldObservance : ¬ binds before)
    (instantDuty : ∀ t, instituted t → binds t) :
    ¬ instituted before := fun h => oldObservance (instantDuty _ h)

/-- III.66.2, ad 3. Aquinas regards the future reading of John 3 as more plausible. Under that reading the announcement can occur before the obligation it announces. The proof distinguishes the time of the speech from the time governed by the precept. -/
theorem the_future_reference_of_the_words_to_nicodemus_allows_a_present_announcement_of_a_later_obligation
    {T : Type}
    (conversation future : T)
    (announcedAt bindsAt : T → Prop)
    (john : announcedAt conversation)
    (noPreceptYet : ¬ bindsAt conversation)
    (laterPrecept : bindsAt future) :
    announcedAt conversation ∧ bindsAt future ∧ conversation ≠ future := ⟨john,laterPrecept,fun eqn => noPreceptYet (eqn ▸ laterPrecept)⟩

/-- III.66.2, s. c.. The sermon transmitted under Augustine connects the waters’ cleansing power with Christ’s immersion. On the stated rule that efficacy presupposes institution, a pre-Passion effect excludes an exclusively later beginning. The verbal parallel is in Maximus of Turin, Sermon 64. -/
theorem the_epiphany_sermon_dates_an_effect_of_the_waters_before_the_passion_and_therefore_excludes_an_exclusively_later_institution
    {T : Type}
    (jordan : T)
    (cleansing instituted afterPassion : T → Prop)
    (sermon : cleansing jordan)
    (presupposition : ∀ t, cleansing t → instituted t)
    (earlier : ¬ afterPassion jordan) :
    instituted jordan ∧ ¬ (∀ t, instituted t → afterPassion t) := by
  have established := presupposition _ sermon
  exact ⟨established,fun all => earlier (all _ established)⟩

/-- III.66.2, co.. The Master in IV.3 already argues from the disciples’ earlier ministry. Aquinas dates the giving of efficacy specifically to the Jordan and the imposition of the universal precept after the Resurrection. Earlier efficacy rebuts late institution and leaves room for the later command. -/
theorem the_disciples_earlier_practice_rules_out_a_first_institution_at_the_later_universal_commission
    {T : Type}
    (judea commission : T)
    (operative instituted binds : T → Prop)
    (firstAtCommission : Prop)
    (ministry : operative judea)
    (necessity : ∀ t, operative t → instituted t)
    (lateDating : firstAtCommission → ¬ instituted judea)
    (earlyDuty : ¬ binds judea)
    (risen : binds commission) :
    (instituted judea ∧ ¬ firstAtCommission) ∧ (binds commission ∧ ¬ binds judea) := ⟨Lombard.apostolic_baptism_before_the_passion_excludes_first_institution_after_the_resurrection judea operative instituted firstAtCommission ministry necessity lateDating,risen,earlyDuty⟩

/-- III.66.3, arg. 1. Dionysius and Damascene call baptism illumination, and John foretells baptism with fire. The comparison of materials would favor fire if the role to be signified were that of the illuminator. -/
theorem the_preference_for_fire_depends_on_assigning_active_illumination_to_the_person_being_baptized
    {R : Type}
    (fire : R)
    (givesLight suitableForActiveIllumination : R → Prop)
    (active : givesLight fire)
    (sign : ∀ x, givesLight x → suitableForActiveIllumination x) :
    suitableForActiveIllumination fire := sign _ active

/-- III.66.3, ad 1. The recipient is enlightened through hearing in Romans 10. Aquinas distinguishes the role of a transparent medium from that of the source. He also gives three readings of the fire in Matthew 3, the Spirit at Pentecost, purifying tribulation, and judgment, under the names of Jerome, Chrysostom and Hilary. -/
theorem receiving_the_light_of_faith_fits_a_transparent_medium_even_when_fire_supplies_light_actively
    {M : Type}
    (water fire : M)
    (receivesLight activelyGivesLight signifiesReception : M → Prop)
    (transparent : receivesLight water ∧ ¬ activelyGivesLight water)
    (luminous : activelyGivesLight fire)
    (comparison : ∀ m, receivesLight m → signifiesReception m) :
    signifiesReception water ∧ water ≠ fire := ⟨comparison _ transparent.1,fun eqn => transparent.2 (eqn ▸ luminous)⟩

/-- III.66.3, arg. 2. Wine and oil can perform a cleansing function. A counterexample to the exclusivity of water follows only if that function is itself a sufficient condition for material eligibility. -/
theorem other_materials_that_can_cleanse_count_against_exclusivity_only_if_cleansing_alone_suffices_for_sacramental_matter
    {M : Type}
    (oil water : M)
    (cleanses eligible : M → Prop)
    (cleansing : cleanses oil)
    (difference : oil ≠ water)
    (sufficiency : ∀ x, cleanses x → eligible x) :
    ¬ (∀ x, eligible x → x = water) := fun only => difference (only _ (sufficiency _ cleansing))

/-- III.66.3, ad 2. Aquinas adds ordinary use, absence of residual odor, and abundance. Lombard IV.3 likewise asks why the matter chosen was so common. In a place where wine is lacking and water available, a person can still find suitable matter. The argument takes divine institution as a premise. -/
theorem local_availability_serves_a_common_need_in_a_way_that_other_cleansing_substances_may_fail_to_serve
    {P M : Type}
    (place : P)
    (water wine : M)
    (available : P → M → Prop)
    (validMatter : M → Prop)
    (supply : available place water)
    (shortage : ¬ available place wine)
    (institution : validMatter water)
    (onlyWater : ∀ x, validMatter x → x = water) :
    (∃ x, available place x ∧ validMatter x) ∧ water ≠ wine ∧ ¬ validMatter wine := Lombard.the_choice_of_a_common_baptismal_matter_can_avoid_a_barrier_at_a_particular_place place water wine available validMatter supply shortage institution onlyWater

/-- III.66.3, arg. 3. John 19 describes water and blood flowing together, and Revelation speaks of cleansing in Christ’s blood. The objection would transfer the ritual use of water to blood from that common origin. -/
theorem the_common_origin_at_christs_side_would_make_blood_baptismal_matter_if_origin_alone_determined_its_ritual_use
    {M : Type}
    (water blood : M)
    (fromSide baptismalMatter : M → Prop)
    (john : fromSide water ∧ fromSide blood)
    (waterUse : baptismalMatter water)
    (transfer : ∀ x y, fromSide x → fromSide y → baptismalMatter x → baptismalMatter y) :
    baptismalMatter blood := transfer _ _ john.1 john.2 waterUse

/-- III.66.3, ad 3. Aquinas assigns water to washing, blood to redemption and the Eucharist. Baptism derives efficacy from Christ’s blood on this account. This distinction separates dependence on a source from identity with the material sign. -/
theorem a_common_source_of_redemption_allows_different_visible_signs_for_washing_and_nourishment
    {M : Type}
    (water blood : M)
    (derivesPowerFrom : M → M → Prop)
    (signifiesWashing : M → Prop)
    (efficacy : derivesPowerFrom water blood)
    (signGiven : signifiesWashing water)
    (distinction : water ≠ blood) :
    (signifiesWashing water ∧ derivesPowerFrom water blood) ∧ ¬ (∀ x y, derivesPowerFrom x y → x = y) := ⟨⟨signGiven,efficacy⟩,fun all => distinction (all _ _ efficacy)⟩

/-- III.66.3, arg. 4. The objection accepts that Christ touched the Jordan. It assumes that transmission of baptismal capacity requires continuous local contact with that water. A geographically separate font would fail that test. -/
theorem the_contiguity_hypothesis_would_exclude_a_font_physically_separate_from_the_jordan
    {M : Type}
    (font : M)
    (contiguous eligible : M → Prop)
    (distant : ¬ contiguous font)
    (transfer : ∀ w, eligible w → contiguous w) :
    ¬ eligible font := fun h => distant (transfer _ h)

/-- III.66.3, ad 4. The Epiphany image of the blessing filling all fountains is read through likeness of species. A font containing the same kind of matter satisfies this rule even in the absence of spatial continuity. The proof treats the rule as one of institution. -/
theorem common_membership_in_the_kind_water_reaches_a_separate_font_without_requiring_local_continuity_with_the_jordan
    {M : Type}
    (font : M)
    (waterKind connected eligible : M → Prop)
    (distantFont : waterKind font ∧ ¬ connected font)
    (kindRule : ∀ m, waterKind m → eligible m) :
    eligible font ∧ ¬ (∀ m, eligible m → connected m) := by
  have suitable := kindRule _ distantFont.1
  exact ⟨suitable,fun all => distantFont.2 (all _ suitable)⟩

/-- III.66.3, arg. 5. A blessing belongs to solemn baptism. The objection generalizes from the solemn celebration to every valid baptism. The validity condition follows if the two domains coincide in this respect. -/
theorem a_customary_blessing_entails_a_restriction_on_matter_only_if_every_feature_of_solemn_celebration_is_required_for_validity
    {R : Type}
    (solemn blessed valid : R → Prop)
    (practice : ∀ r, solemn r → blessed r)
    (extension : ∀ r, valid r → solemn r) :
    ∀ r, valid r → blessed r := fun r h => practice r (extension r h)

/-- III.66.3, ad 5. Aquinas describes the blessing as stirring devotion and opposing spiritual impediments. The Master similarly distinguishes the rite from solemn ornament. The unadorned case, under the ordinary conditions for baptism used here, refutes a universal necessity of the blessing. -/
theorem the_possibility_of_baptism_without_a_solemn_blessing_separates_material_fitness_from_ceremonial_ornament
    {R : Type}
    (plain : R)
    (water words valid blessed : R → Prop)
    (matter : water plain)
    (form : words plain)
    (unadorned : ¬ blessed plain)
    (sufficient : ∀ r, water r → words r → valid r) :
    valid plain ∧ ¬ (∀ r, valid r → blessed r) := Lombard.the_absence_of_baptismal_ornament_does_not_entail_the_absence_of_baptism plain water words valid blessed matter form unadorned sufficient

/-- III.66.3, s. c.. John 3 makes rebirth of water and the Spirit a condition for entry into the kingdom. Aquinas takes the naming of water as scriptural warrant for its material place. This necessity formula alone is not used to deny his later account of baptism of blood or of desire. -/
theorem john_three_names_water_and_the_spirit_together_in_the_account_of_birth_from_above
    {P : Type}
    (enters rebornOfWaterAndSpirit : P → Prop)
    (person : P)
    (john : ∀ p, enters p → rebornOfWaterAndSpirit p)
    (lacksBirth : ¬ rebornOfWaterAndSpirit person) :
    ¬ enters person := fun entry => lacksBirth (john _ entry)

end Aquinas.BaptismAsAppliedWashingAndItsInstitution
