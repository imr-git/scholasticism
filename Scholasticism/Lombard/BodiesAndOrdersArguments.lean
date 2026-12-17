import Scholasticism.Lombard.AngelicGraceAndPowerArguments
namespace Lombard

/-- II.8.1 §3 and 2 §§2–5, on one proposed account. SCTA pll2d8c1-d1e3550. Visible use on an occasion and continual embodiment have different truth conditions. -/
theorem using_a_bodily_sign_does_not_establish_a_permanent_body_of_the_messenger {Messenger Time : Type}
    (angel : Messenger)
    (mission afterward : Time)
    (usesBody : Messenger → Time → Prop)
    (visible : usesBody angel mission)
    (dismissed : ¬ usesBody angel afterward) :
    ¬ (∀ a t, usesBody a t → ∀ u, usesBody a u) := by
  intro permanence
  exact dismissed (permanence angel mission visible afterward)

/-- II.8.4 §§2–4. SCTA pll2d8c4-d1e3520, pll2d8c4-d1e3539, pll2d8c4-d1e3588. The creature causing an effect is excluded from an indwelling reserved to the creator. -/
theorem operation_in_a_mind_does_not_imply_substantial_indwelling_by_a_fallen_spirit {Agent Soul : Type}
    (fallen : Agent)
    (soul : Soul)
    (influences fillsSubstantially : Agent → Soul → Prop)
    (creator : Agent → Prop)
    (effect : influences fallen soul)
    (created : ¬ creator fallen)
    (exclusive : ∀ a x, fillsSubstantially a x → creator a) :
    influences fallen soul ∧ ¬ fillsSubstantially fallen soul := by
  exact ⟨effect, fun h => created (exclusive fallen soul h)⟩

/-- II.9.3 §§1–2. SCTA pll2d9c3-d1e3514, pll2d9c3-d1e3522, pll2d9c3-d1e3540. Common gifts are given in unequal degrees and their possession does not uniquely identify an order. -/
theorem a_gift_that_names_one_order_can_belong_to_another_order {Order Gift : Type}
    (cherub seraph : Order)
    (knowledge : Gift)
    (has namedFor : Order → Gift → Prop)
    (name : namedFor cherub knowledge)
    (share : has seraph knowledge)
    (different : seraph ≠ cherub) :
    namedFor cherub knowledge ∧ ¬ (∀ a, has a knowledge → a = cherub) := by
  exact ⟨name, fun uniqueOrder => different (uniqueOrder seraph share)⟩

/-- II.9.3 §§3–5. SCTA pll2d9c3-d1e3555, pll2d9c3-d1e3569, pll2d9c3-d1e3584. Scope of comparison is significant even if a common measure of knowledge is used. -/
theorem superiority_to_lower_orders_does_not_entail_superiority_to_every_order
    (seraph cherub lower : Nat)
    (superior : cherub < seraph)
    (aboveLower : lower < cherub) :
    lower < cherub ∧ ¬ (seraph ≤ cherub) := by
  omega

/-- II.9.5 §§1–2. SCTA pll2d9c5-d1e3517. Common membership need not equalize dignity, as with the human orders and the interpretation of Lucifer’s original excellence. -/
theorem one_heavenly_order_can_include_members_with_unequal_dignity {Spirit Order : Type}
    (first second : Spirit)
    (order : Spirit → Order)
    (dignity : Spirit → Nat)
    (shared : order first = order second)
    (unequal : dignity first < dignity second) :
    ¬ (∀ a b, order a = order b → dignity a = dignity b) := by
  intro equalized
  have eq := equalized first second shared
  omega

/-- II.9.6 §§1–3. SCTA pll2d9c6-d1e3517, pll2d9c6-d1e3522. Distribution among existing orders excludes a newly necessary separate rank for human members. -/
theorem restoring_within_existing_orders_need_not_add_a_tenth_order {Person Order : Type}
    (rank : Person → Order)
    (ranksBefore : Order → Prop)
    (enters : Person → Prop)
    (distribution : ∀ p, enters p → ranksBefore (rank p)) :
    ¬ (∃ p, enters p ∧ ¬ ranksBefore (rank p)) := by
  rintro ⟨p, admitted, novel⟩
  exact novel (distribution p admitted)

/-- II.9 c.7, SCTA pll2d9c7-d1e3545. Augustine leaves open a more populous city. Replacing every loss supplies a lower bound while the number of additional citizens remains open. -/
theorem freedom_from_numerical_loss_gives_a_lower_bound_without_an_exact_count_of_the_saved
    (fallen replacement additional : Nat)
    (restoration : replacement = fallen) :
    fallen ≤ replacement + additional ∧ (replacement + additional = fallen ↔ additional = 0) := by
  omega

/-- II.9 c.3 §1. The source ranks the two characteristic gifts by the formative role of knowledge in judgment. SCTA pll2d9c3-d1e3519. -/
theorem the_rank_assigned_to_cherubim_depends_on_the_priority_given_to_knowledge_over_judgment {Order Gift : Type}
    (cherubim thrones : Order)
    (knowledge judgmentGift : Gift)
    (distinctive : Order → Gift)
    (forms : Gift → Gift → Prop)
    (rank : Gift → Nat)
    (wisdom : distinctive cherubim = knowledge)
    (bench : distinctive thrones = judgmentGift)
    (informs : forms knowledge judgmentGift)
    (valuation : ∀ x y, forms x y → rank y < rank x) :
    rank (distinctive thrones) < rank (distinctive cherubim) ∧ cherubim ≠ thrones := by
  have higher : rank (distinctive thrones) < rank (distinctive cherubim) := by
    simpa only [wisdom, bench] using valuation knowledge judgmentGift informs
  refine ⟨higher, ?_⟩
  intro same
  exact Nat.lt_irrefl _ (same ▸ higher)

/-- II.9. Gregory’s reading of the Song of Moses counts those who remained, while the alternative counts the fallen. Augustine’s lower bound allows surplus. SCTA pll2d9c7-d1e3517. -/
theorem the_number_of_steadfast_angels_and_the_number_of_fallen_angels_determine_distinct_counting_rules
    (remaining fallen saved : Nat)
    (gregory : saved = remaining) :
    (saved = fallen ↔ remaining = fallen) ∧ remaining + saved = remaining + remaining ∧ (∀ extra, fallen ≤ fallen + extra ∧ (fallen + extra = fallen ↔ extra = 0)) := by
  refine ⟨by omega, by omega, ?_⟩
  intro extra
  exact freedom_from_numerical_loss_gives_a_lower_bound_without_an_exact_count_of_the_saved fallen fallen extra rfl

/-- II.8. The first school posits a persistent body in the good angel. A denser covering determines visibility to mortals. SCTA pll2d8c1-d1e3517. -/
theorem the_corporeal_school_can_distinguish_a_persistent_subtle_body_from_a_temporary_visible_covering {Spirit Stage : Type}
    (messenger : Spirit)
    (mission afterMission : Stage)
    (subtleBody wearsCover visible : Spirit → Stage → Prop)
    (goodSpirit : ∀ t, subtleBody messenger t)
    (clothed : wearsCover messenger mission)
    (removed : ¬ wearsCover messenger afterMission)
    (appearance : ∀ t, visible messenger t ↔ wearsCover messenger t) :
    (subtleBody messenger mission ∧ visible messenger mission) ∧ (subtleBody messenger afterMission ∧ ¬ visible messenger afterMission) ∧ ¬ (∀ a t, wearsCover a t → ∀ u, wearsCover a u) := by
  have temporary := using_a_bodily_sign_does_not_establish_a_permanent_body_of_the_messenger messenger mission afterMission wearsCover clothed removed
  exact ⟨⟨goodSpirit mission, (appearance mission).2 clothed⟩, ⟨goodSpirit afterMission, fun seen => removed ((appearance afterMission).1 seen)⟩, temporary⟩

/-- II.8. In Literal Genesis III.10.14 Augustine conditionally grants an aerial constitution and explains why it would not oppose Genesis on birds coming from water. Lombard reports rival readings of the quotation. SCTA pll2d8c1-d1e3523. -/
theorem augustines_conditional_accommodation_of_aerial_creatures_to_genesis_does_not_assert_the_hypothesis {Reading : Type}
    (grant suspend : Reading)
    (acceptAerial birdsFromWater consistent : Reading → Prop)
    (concession : acceptAerial grant)
    (suspension : ¬ acceptAerial suspend)
    (scripture : ∀ w, birdsFromWater w)
    (reconciliation : ∀ w, birdsFromWater w → acceptAerial w → consistent w) :
    (acceptAerial grant ∧ birdsFromWater grant ∧ consistent grant) ∧ (birdsFromWater suspend ∧ ¬ acceptAerial suspend) ∧ ¬ (∀ w, birdsFromWater w → (acceptAerial w → consistent w) → acceptAerial w) := by
  refine ⟨⟨concession, scripture grant, reconciliation grant (scripture grant) concession⟩, ⟨scripture suspend, suspension⟩, ?_⟩
  intro inference
  exact suspension (inference suspend (scripture suspend) (reconciliation suspend (scripture suspend)))

/-- II.8. Bede combines expulsion from the hearts of the faithful with the continuing work of persecution. Lombard explains expulsion through the cessation of permission to harm in the case at issue. SCTA pll2d8c4-d1e3576. -/
theorem expulsion_from_one_heart_need_not_end_influence_elsewhere_or_imply_substantial_entry {Agent Soul : Type}
    (fallen : Agent)
    (firstSoul otherSoul : Soul)
    (influences fillsSubstantially : Agent → Soul → Prop)
    (creator : Agent → Prop)
    (permitted : Agent → Soul → Prop)
    (outside : ¬ creator fallen)
    (guarded : ¬ permitted fallen firstSoul)
    (condition : ∀ a x, influences a x → permitted a x)
    (otherEffect : influences fallen otherSoul)
    (exclusive : ∀ a x, fillsSubstantially a x → creator a) :
    (¬ influences fallen firstSoul ∧ influences fallen otherSoul) ∧ firstSoul ≠ otherSoul ∧ ¬ fillsSubstantially fallen otherSoul := by
  have firstFree : ¬ influences fallen firstSoul := fun effect => guarded (condition fallen firstSoul effect)
  have other := operation_in_a_mind_does_not_imply_substantial_indwelling_by_a_fallen_spirit fallen otherSoul influences fillsSubstantially creator otherEffect outside exclusive
  exact ⟨⟨firstFree, other.1⟩, fun eq => firstFree (eq.symm ▸ other.1), other.2⟩

/-- II.8. Augustine contrasts the common title Lord in the words to Abraham with the personal force of my Son in the heavenly voice. The three persons can cooperate in producing the created sound. SCTA pll2d8c2-d1e3514. -/
theorem the_title_lord_leaves_the_person_open_where_the_voice_naming_my_son_identifies_the_father {Person Voice : Type}
    (father son spirit : Person)
    (utterance : Voice)
    (lord : Person → Prop)
    (speaksAsFather makesVoice : Person → Voice → Prop)
    (common : lord father ∧ lord son)
    (distinct : father ≠ son)
    (message : speaksAsFather father utterance)
    (relation : ∀ p, speaksAsFather p utterance → p = father)
    (cooperation : makesVoice father utterance ∧ makesVoice son utterance ∧ makesVoice spirit utterance) :
    (lord father ∧ lord son ∧ father ≠ son) ∧ (speaksAsFather father utterance ∧ ¬ speaksAsFather son utterance) ∧ makesVoice spirit utterance ∧ ¬ (∀ p, makesVoice p utterance → speaksAsFather p utterance) := by
  have unique : ¬ speaksAsFather son utterance := fun yes => distinct (relation son yes).symm
  exact ⟨⟨common.1, common.2, distinct⟩, ⟨message, unique⟩, cooperation.2.2, fun collapse => unique (collapse son cooperation.2.1)⟩

/-- II.8. The two alternatives at the end of Augustine’s narrower question each assume a spiritual body of the angel. The wider question also allowed a creature fashioned for the apparition alone. SCTA pll2d8c3-d1e3537, pll2d8c3-d1e3514. SCTA pll2d8c3-d1e3555. -/
theorem two_proposed_modes_of_an_angelic_appearance_presuppose_an_owned_body_without_deciding_between_them {Case : Type}
    (clothing transformation freshSign : Case)
    (takesCover changesOwn hasOwnBody realAppearance : Case → Prop)
    (garment : takesCover clothing ∧ ¬ changesOwn clothing)
    (change : changesOwn transformation ∧ ¬ takesCover transformation)
    (preservation : ∀ x, takesCover x → hasOwnBody x)
    (alteration : ∀ x, changesOwn x → hasOwnBody x)
    (effects : realAppearance clothing ∧ realAppearance transformation)
    (alternative : realAppearance freshSign ∧ ¬ hasOwnBody freshSign) :
    (hasOwnBody clothing ∧ hasOwnBody transformation) ∧ (¬ (∀ x, realAppearance x → takesCover x) ∧ ¬ (∀ x, realAppearance x → changesOwn x)) ∧ ¬ (∀ x, realAppearance x → hasOwnBody x) := by
  have first := preservation clothing garment.1
  have second := alteration transformation change.1
  exact ⟨⟨first, second⟩, ⟨fun h => change.2 (h transformation effects.2), fun h => garment.2 (h clothing effects.1)⟩, fun h => alternative.2 (h freshSign alternative.1)⟩

/-- II.8. Under either of the two angelic accounts there is a genuinely visible created figure. The mutable character of a visible thing excludes identifying either figure with divine essence. SCTA pll2d8c3-d1e3537. SCTA pll2d8c3-d1e3561. -/
theorem the_immutability_of_divine_essence_distinguishes_it_from_the_visible_form_in_either_angelic_hypothesis {Reality : Type}
    (garment transformed god : Reality)
    (visible mutable : Reality → Prop)
    (first : visible garment)
    (second : visible transformed)
    (sensible : ∀ x, visible x → mutable x)
    (immutable : ¬ mutable god) :
    (garment ≠ god ∧ transformed ≠ god) ∧ ¬ visible god ∧ ¬ (∃ x, visible x ∧ x = god) := by
  have left := visible_form_is_distinct_from_divine_essence garment god visible mutable first sensible immutable
  have right := visible_form_is_distinct_from_divine_essence transformed god visible mutable second sensible immutable
  refine ⟨⟨left.1, right.1⟩, left.2, ?_⟩
  rintro ⟨x, seen, rfl⟩
  exact left.2 seen

/-- II.8. Lombard distinguishes what the Gospel reports about entering and leaving a person from its interpretation as substantial entry into that person’s mind. Gennadius supplies the stronger doctrine of the creator’s exclusive access. SCTA pll2d8c4-d1e3514, pll2d8c4-d1e3520. SCTA pll2d8c4-d1e3517. -/
theorem the_gospels_report_of_entry_into_a_person_does_not_itself_identify_substantial_entry_into_the_mind {Agent Soul : Type}
    (demon : Agent)
    (soul : Soul)
    (reportedEntry influences fillsSubstantially : Agent → Soul → Prop)
    (creator : Agent → Prop)
    (account : reportedEntry demon soul)
    (oppression : influences demon soul)
    (creature : ¬ creator demon)
    (exclusive : ∀ a x, fillsSubstantially a x → creator a) :
    (reportedEntry demon soul ∧ influences demon soul ∧ ¬ fillsSubstantially demon soul) ∧ ¬ (∀ a x, reportedEntry a x → fillsSubstantially a x) := by
  have separation := operation_in_a_mind_does_not_imply_substantial_indwelling_by_a_fallen_spirit demon soul influences fillsSubstantially creator oppression creature exclusive
  exact ⟨⟨account, separation⟩, fun inference => separation.2 (inference demon soul account)⟩

/-- II.8. Bede preserves tempted and, from another translation, filled at Acts 5.3. Created agency in this case operates by instigation, which supplies an interpretation of both wordings without substantial entry. SCTA pll2d8c4-d1e3539. -/
theorem bedes_readings_tempted_and_filled_converge_on_the_instigation_of_ananias {Case Reading : Type}
    (ananias : Case)
    (tempted filled : Reading)
    (describes : Reading → Case → Prop)
    (instigated substantiallyFilled : Case → Prop)
    (variants : tempted ≠ filled)
    (deception : instigated ananias)
    (first : ∀ x, instigated x → describes tempted x)
    (second : ∀ x, instigated x → describes filled x)
    (createdAgent : ¬ substantiallyFilled ananias) :
    (tempted ≠ filled ∧ describes tempted ananias ∧ describes filled ananias) ∧ ¬ (∀ x, describes filled x → substantiallyFilled x) := by
  have one := first ananias deception
  have two := second ananias deception
  exact ⟨⟨variants, one, two⟩, fun rule => createdAgent (rule ananias two)⟩

/-- II.8. Bede’s second passage is on the viper at Acts 28.3–5. In the original the excluded spirit tries to obstruct the teachers, while the narrative says Paul suffered no harm. SCTA pll2d8c4-d1e3576. -/
theorem an_attempt_to_impede_pauls_teaching_is_distinct_from_a_harmful_outcome_in_the_viper_figure {Case : Type}
    (viper : Case)
    (strikes handHarmed seeksToHinder teachingHindered : Case → Prop)
    (assault : strikes viper)
    (unhurt : ¬ handHarmed viper)
    (figure : ∀ x, strikes x → seeksToHinder x)
    (completion : ∀ x, teachingHindered x → handHarmed x) :
    (seeksToHinder viper ∧ ¬ teachingHindered viper) ∧ ¬ (∀ x, seeksToHinder x → teachingHindered x) := by
  have attempt := figure viper assault
  have unsuccessful : ¬ teachingHindered viper := fun h => unhurt (completion viper h)
  exact ⟨⟨attempt, unsuccessful⟩, fun h => unsuccessful (h viper attempt)⟩

/-- II.9. The initial objection reads the Pauline naming of fallen principalities and powers as showing that the corresponding orders already existed before the fall. The temporal premise is exposed. SCTA pll2d9c4-d1e3517. -/
theorem the_argument_from_fallen_principalities_to_prior_orders_requires_a_rule_from_the_retained_name_to_prior_membership {Spirit Order : Type}
    (fallenPrince fallenPower : Spirit)
    (principality power : Order)
    (named wasMember : Spirit → Order → Prop)
    (existedBeforeFall : Order → Prop)
    (pauline : named fallenPrince principality ∧ named fallenPower power)
    (membership : ∀ x rankName, wasMember x rankName → existedBeforeFall rankName) :
    (∀ x rankName, named x rankName → wasMember x rankName) → existedBeforeFall principality ∧ existedBeforeFall power := by
  intro retention
  exact ⟨membership fallenPrince principality (retention fallenPrince principality pauline.1), membership fallenPower power (retention fallenPower power pauline.2)⟩

/-- II.9. The Master answers that natural fitness and the gifts which the fallen would have received on perseverance can account for naming them by orders. Such a name entails no actual membership at the initial stage. SCTA pll2d9c4-d1e3539. -/
theorem the_counterfactual_grant_if_they_had_stood_explains_the_title_without_actual_prior_membership {Stage Spirit Order : Type}
    (initial : Stage)
    (rebel : Spirit)
    (rank : Order)
    (suited commonGift orderEstablished : Stage → Prop)
    (named wouldReceiveIfSteadfast actualMember : Spirit → Order → Prop)
    (nature : suited initial)
    (beforeGrace : ¬ commonGift initial)
    (constitution : ∀ t, orderEstablished t → commonGift t)
    (counterfactual : wouldReceiveIfSteadfast rebel rank)
    (naming : ∀ x rankName, wouldReceiveIfSteadfast x rankName → named x rankName)
    (membership : ∀ x rankName, actualMember x rankName → orderEstablished initial) :
    (suited initial ∧ ¬ orderEstablished initial) ∧ (named rebel rank ∧ ¬ actualMember rebel rank) ∧ ¬ (∀ x rankName, named x rankName → actualMember x rankName) := by
  have earlier := natural_fitness_precedes_the_gracious_order initial suited commonGift orderEstablished nature beforeGrace constitution
  have title := naming rebel rank counterfactual
  have absent : ¬ actualMember rebel rank := fun actual => earlier.2 (membership rebel rank actual)
  exact ⟨earlier, ⟨title, absent⟩, fun transfer => absent (transfer rebel rank title)⟩

/-- II.9. Quaracchi I p.348 §64 and the independently transcribed fuller text assign greater subtlety and greater discernment to the higher class. An omission in SCTA attaches the lower comparison of intelligence to the higher subject. SCTA pll2d9c4-d1e3539. -/
theorem both_natural_comparisons_in_the_fuller_text_can_precede_the_gracious_constitution_of_an_order {Spirit Stage : Type}
    (higher lower : Spirit)
    (initial : Stage)
    (subtlety discernment : Spirit → Nat)
    (suited commonGift orderEstablished : Stage → Prop)
    (first : subtlety lower < subtlety higher)
    (second : discernment lower < discernment higher)
    (nature : suited initial)
    (beforeGrace : ¬ commonGift initial)
    (constitution : ∀ s, orderEstablished s → commonGift s) :
    (subtlety lower < subtlety higher ∧ discernment lower < discernment higher) ∧ higher ≠ lower ∧ ¬ (discernment higher ≤ discernment lower) ∧ ¬ orderEstablished initial := by
  have ranks := natural_fitness_precedes_the_gracious_order initial suited commonGift orderEstablished nature beforeGrace constitution
  have two : higher ≠ lower := by
    intro same
    subst higher
    exact Nat.lt_irrefl _ first
  exact ⟨⟨first, second⟩, two, Nat.not_le_of_lt second, ranks.2⟩

/-- The nine order names in Lombard II.9. The names can be held fixed while their relative rankings are compared. -/
inductive AngelicChoir where
  | seraphim | cherubim | thrones | dominations | principalities | powers | virtues | archangels | angels
  deriving DecidableEq

namespace AngelicChoir

/-- The second enumeration in Sentences II.9.1, in descending order. -/
def mastersRanking : List AngelicChoir :=
  [.seraphim, .cherubim, .thrones, .dominations, .principalities, .powers, .virtues, .archangels, .angels]

/-- The enumeration in the Celestial Hierarchy VI.2, VIII and IX, using the corresponding Latin order names. -/
def dionysianRanking : List AngelicChoir :=
  [.seraphim, .cherubim, .thrones, .dominations, .virtues, .powers, .principalities, .archangels, .angels]

/-- The exchange the two enumerations require, leaving the other seven names fixed. -/
def exchangeMiddleAndLower : AngelicChoir → AngelicChoir
  | .principalities => .virtues
  | .virtues => .principalities
  | other => other

end AngelicChoir

/-- II.9.1. The two authorities give three triads and the same nine names. Comparing their enumerations distinguishes their positions for Principalities and Virtues. SCTA pll2d9c1-d1e3514, pll2d9c1-d1e3526. -/
theorem the_nine_named_orders_agree_in_membership_but_principalities_and_virtues_exchange_places_in_the_two_lists :
    AngelicChoir.mastersRanking.length = 9 ∧ AngelicChoir.dionysianRanking.length = 9 ∧
    (∀ x : AngelicChoir, x ∈ AngelicChoir.mastersRanking ∧ x ∈ AngelicChoir.dionysianRanking) ∧
    AngelicChoir.mastersRanking.map AngelicChoir.exchangeMiddleAndLower = AngelicChoir.dionysianRanking ∧
    AngelicChoir.mastersRanking[4]? = some .principalities ∧ AngelicChoir.dionysianRanking[4]? = some .virtues ∧
    AngelicChoir.mastersRanking[6]? = some .virtues ∧ AngelicChoir.dionysianRanking[6]? = some .principalities := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro order
  cases order <;> decide


end Lombard
