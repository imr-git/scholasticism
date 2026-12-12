import Scholasticism.Aquinas.PublicJudgmentAndTheDutyOfAnOffice

namespace Aquinas.NamingTheSacrificeAndIdentifyingTheVictim

/-- III.83.1, arg. 1. Hebrews 10:14 attributes enduring perfection to one offering. The objection requires a distinct act at the altar and the qualification that immolation means the historical offering. -/
theorem one_unrepeatable_oblation_in_hebrews_rules_out_another_immolation_in_the_sense_of_a_second_historical_offering
    {E : Type}
    (cross altar : E)
    (historicalOffering immolation : E → Prop)
    (history : historicalOffering cross)
    (different : altar ≠ cross)
    (unique : ∀ a b, historicalOffering a → historicalOffering b → a = b)
    (reading : ∀ a, immolation a → historicalOffering a) :
    ¬ immolation altar := fun h => different (unique _ _ (reading _ h) history)

/-- III.83.1, ad 1. The reply recalls the offering of one body at many places. Lombard IV.12 c.5 transmits the same argument under Ambrose, and Chrysostom’s homily on Hebrews contrasts it with the substitution of distinct animals. -/
theorem many_altars_do_not_multiply_sacrificial_victims_when_the_offered_body_is_the_same
    {L B V : Type}
    (here there : L)
    (bodyAt : L → B)
    (body : B)
    (victimOf : B → V)
    (places : here ≠ there)
    (first : bodyAt here = body)
    (second : bodyAt there = body) :
    ∃ a b, a ≠ b ∧ victimOf (bodyAt a) = victimOf (bodyAt b) := Lombard.distinct_altars_can_offer_one_victim_because_the_victim_is_identified_by_the_body_offered here there bodyAt body victimOf places first second

/-- III.83.1, arg. 2. The offering of Ephesians 5:2 took place on the cross. The objection transfers the manner of that immolation to every event that may bear its name. -/
theorem absence_of_a_second_crucifixion_rules_out_immolation_only_when_crucifixion_is_required_of_every_use_of_the_name
    {E : Type}
    (cross celebration : E)
    (crucifixion immolation : E → Prop)
    (history : crucifixion cross ∧ immolation cross)
    (noRepetition : ¬ crucifixion celebration)
    (condition : ∀ e, immolation e → crucifixion e) :
    immolation cross ∧ ¬ immolation celebration := ⟨history.2,fun h => noRepetition (condition _ h)⟩

/-- III.83.1, ad 2. Aquinas pairs two representations. The altar represents the instrument of the historical sacrifice while the rite represents that historical action. Neither identity is required for this naming. -/
theorem the_altars_relation_to_the_cross_and_the_celebrations_relation_to_the_passion_ground_a_representative_use_of_both_names
    {S : Type}
    (altar cross rite passion : S)
    (represents : S → S → Prop)
    (properName : S → S)
    (bearsName : S → S → Prop)
    (site : represents altar cross)
    (act : represents rite passion)
    (transfer : ∀ x y, represents x y → bearsName x (properName y)) :
    bearsName altar (properName cross) ∧ bearsName rite (properName passion) := ⟨transfer _ _ site,transfer _ _ act⟩

/-- III.83.1, arg. 3. The objection identifies the priest with the immediate celebrant and reads the identity of priest and victim stated in On the Trinity IV solely at that level. -/
theorem augustines_identity_of_priest_and_victim_would_exclude_the_celebration_if_identity_were_required_of_the_visible_minister
    {C P : Type}
    (rite : C)
    (visiblePriest victim : C → P)
    (immolation : C → Prop)
    (different : visiblePriest rite ≠ victim rite)
    (criterion : ∀ c, immolation c → visiblePriest c = victim c) :
    ¬ immolation rite := fun h => different (criterion _ h)

/-- III.83.1, ad 3. The priest’s words are pronounced in the person and power of Christ. The principal represented and the victim offered are the same under that description. -/
theorem identity_of_priest_and_victim_can_hold_of_the_represented_principal_while_the_visible_celebrant_remains_distinct
    {P : Type}
    (celebrant christ victim : P)
    (represents : P → P → Prop)
    (authorized : represents celebrant christ)
    (gift : victim = christ)
    (distinction : celebrant ≠ christ) :
    (represents celebrant victim ∧ celebrant ≠ victim) ∧ ¬ (∀ p q, represents p q → p = q) := by
  subst victim
  exact ⟨⟨authorized,distinction⟩,fun h => distinction (h _ _ authorized)⟩

/-- III.83.1, s. c.. The authority under Prosper’s name distinguishes once in himself from daily in the sacrament. Augustine’s letter to Boniface uses this distinction in explaining sacramental names. Lombard preserves the paired wording. -/
theorem two_sacramental_commemorations_of_one_immolation_do_not_entail_two_historical_immolations
    {A E : Type}
    (first second : A)
    (cross : E)
    (remembered : A → E)
    (distinct : first ≠ second)
    (earlier : remembered first = cross)
    (later : remembered second = cross) :
    remembered first = remembered second ∧ ¬ (∀ a b, remembered a = remembered b → a = b) := ⟨earlier.trans later.symm,Lombard.repeated_acts_of_commemoration_do_not_entail_repeated_historical_immolations first second cross remembered distinct earlier later⟩

/-- III.83.1, co.. Aquinas distinguishes naming the image after the sacrifice it represents and the present sharing of the fruit of the Passion. He assigns the latter ground to this sacrament in contrast to the ancient figure. The secret of the Mass supplies liturgical testimony. -/
theorem the_ancient_figure_and_the_eucharistic_celebration_can_both_bear_the_name_of_the_passion_while_differing_in_communicating_its_fruit
    {R : Type}
    (eucharist figure : R)
    (represents communicates calledSacrifice : R → Prop)
    (memorial : represents eucharist)
    (effective : communicates eucharist)
    (typeSign : represents figure)
    (limit : ¬ communicates figure)
    (naming : ∀ r, represents r → calledSacrifice r) :
    (calledSacrifice eucharist ∧ communicates eucharist) ∧ (calledSacrifice figure ∧ ¬ communicates figure) ∧ ¬ (∀ r, represents r → communicates r) := by
  have cases := Aquinas.Tertia.representation_and_application_supply_distinct_grounds_for_sacrificial_predication R eucharist figure represents communicates memorial effective typeSign limit
  obtain ⟨r,sign,no⟩ := cases.2
  exact ⟨⟨naming _ memorial,effective⟩,⟨naming _ typeSign,limit⟩,fun h => no (h r sign)⟩

end Aquinas.NamingTheSacrificeAndIdentifyingTheVictim
