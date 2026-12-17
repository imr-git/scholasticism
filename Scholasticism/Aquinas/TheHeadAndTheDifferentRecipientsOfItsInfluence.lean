import Scholasticism.Aquinas.HeadAndMembers

namespace Aquinas.TheHeadAndTheDifferentRecipientsOfItsInfluence

/-- III.8.1, arg. 1. If supplying spiritual movement always means giving the Spirit on one’s own authority, Augustine’s distinction of the human and divine respects appears to exclude Christ’s human headship. -/
theorem the_objection_from_augustine_requires_giving_the_spirit_by_authority_for_every_kind_of_headship
    (humanHead givesMovement givesByAuthority : Prop)
    (functionOfHead : humanHead → givesMovement)
    (extension : givesMovement → givesByAuthority)
    (properGiver : ¬ givesByAuthority) :
    ¬ humanHead := fun h => properGiver (extension (functionOfHead h))

/-- III.8.1, ad 1. The reply distinguishes the power working through Christ’s humanity from the humanity as its instrument. Even the lesser case of apostolic ministry distinguishes supplying an occasion of reception from principal authorship. -/
theorem a_human_action_can_communicate_a_saving_effect_instrumentally_while_the_principal_gives_by_authority
    {A E : Type}
    (humanAct : A)
    (gift : E)
    (instrument : A → Prop)
    (confers principal : A → E → Prop)
    (joined : instrument humanAct)
    (action : ∀ a, instrument a → confers a gift)
    (divinePrerogative : ¬ principal humanAct gift) :
    (confers humanAct gift ∧ ¬ principal humanAct gift) ∧ ¬ (∀ a e, confers a e → principal a e) := by
  have h := action _ joined
  exact ⟨⟨h,divinePrerogative⟩,fun all => divinePrerogative (all _ _ h)⟩

/-- III.8.1, arg. 2. First Corinthians 11:3 names God as head of Christ. A denial that the one so headed could head others requires an unqualified prohibition of nested relations. -/
theorem one_head_above_another_contradicts_the_natural_body_rule_only_when_that_rule_is_transferred_to_every_community
    {P : Type}
    (god christ : P)
    (headOf : P → P → Prop)
    (paul : headOf god christ)
    (naturalRule : ∀ x y z, headOf x y → ¬ headOf y z) :
    ¬ (∃ z, headOf christ z) := fun ⟨z,h⟩ => naturalRule _ _ z paul h

/-- III.8.1, arg. 3. The physical head receives from the heart. The exclusion of Christ as head supposes the same dependence and incompatibility under the metaphor. -/
theorem the_objection_from_the_heart_presupposes_that_particular_dependence_excludes_universal_ecclesial_influence
    (isHead receivesFromHeart universal : Prop)
    (comparison : isHead → receivesFromHeart)
    (exclusivity : receivesFromHeart → ¬ universal)
    (christ : universal) :
    ¬ isHead := fun h => exclusivity (comparison h) christ

/-- III.8.1, ad 3. The head marks visible preeminence among embodied members. The heart is compared to the Spirit as invisible source of life and unity. Distinctive predicates keep the two referents distinct. -/
theorem the_same_body_can_have_a_visible_head_and_an_invisible_source_of_its_unity
    {P : Type}
    (christ spirit : P)
    (publicPreeminence invisibleLife visibleAsHead : P → Prop)
    (humanity : publicPreeminence christ)
    (manifestation : ∀ p, publicPreeminence p → visibleAsHead p)
    (spiritLife : invisibleLife spirit)
    (invisible : ∀ p, invisibleLife p → ¬ visibleAsHead p) :
    visibleAsHead christ ∧ invisibleLife spirit ∧ christ ≠ spirit := ⟨manifestation _ humanity,spiritLife,fun e => invisible _ spiritLife (e ▸ manifestation _ humanity)⟩

/-- III.8.1, s. c.. Ephesians 1 identifies Christ as head over the whole Church. On taking that whole to include each ecclesial community, the scope includes an arbitrarily selected community. -/
theorem the_universal_scope_of_the_head_in_ephesians_includes_each_community_belonging_to_the_church
    {C : Type}
    (parish : C)
    (belongs headed : C → Prop)
    (ecclesial : belongs parish)
    (ephesians : ∀ c, belongs c → headed c) :
    belongs parish ∧ headed parish := ⟨ecclesial,ephesians parish ecclesial⟩

/-- III.8.2, arg. 1. The objection correctly restricts spiritual sensation and motion to the soul as primary recipient. The exclusion of the body requires treating principal receipt as the sole mode of influence. -/
theorem the_body_would_be_excluded_if_receiving_grace_principally_were_required_for_every_effect_of_headship
    {B : Type}
    (body : B)
    (primary headed : B → Prop)
    (capacity : ¬ primary body)
    (restriction : ∀ b, headed b → primary b) :
    ¬ headed body := fun h => capacity (restriction _ h)

/-- III.8.2, arg. 2. Human and animal bodies share corporeality. The inference to animal membership requires carrying the ecclesial relation along that common characteristic. -/
theorem the_objection_from_nonrational_animals_requires_mere_bodiliness_to_suffice_for_ecclesial_headship
    {B : Type}
    (humanBody animalBody : B)
    (sharesBody : B → B → Prop)
    (headed : B → Prop)
    (common : sharesBody humanBody animalBody)
    (transfer : ∀ x y, sharesBody x y → headed x → headed y)
    (outside : ¬ headed animalBody) :
    ¬ headed humanBody := fun h => outside (transfer _ _ common h)

/-- III.8.2, ad 2. Aquinas supplies a condition in which the bodies differ. A common bodily predicate cannot transfer a relation whose explanation invokes a specifically rational form. -/
theorem the_bodys_relation_to_a_rational_soul_blocks_the_inference_from_human_to_animal_bodies
    {B : Type}
    (humanBody animalBody : B)
    (bodily disposedToRational : B → Prop)
    (shared : bodily humanBody ∧ bodily animalBody)
    (human : disposedToRational humanBody)
    (animal : ¬ disposedToRational animalBody) :
    (bodily humanBody ∧ bodily animalBody) ∧ ¬ (∀ b, bodily b → disposedToRational b) ∧ humanBody ≠ animalBody := ⟨shared,fun all => animal (all _ shared.2),fun e => animal (e ▸ human)⟩

/-- III.8.2, arg. 3. Matthew and Luke trace the assumed body to earlier generations. Ruling out headship requires the head to precede each ancestor under this very relation. -/
theorem genealogical_derivation_excludes_priority_only_if_headship_requires_earlier_material_origin
    {P : Type}
    (christ ancestor : P)
    (descends heads : P → P → Prop)
    (genealogy : descends christ ancestor)
    (priority : ∀ x y, heads x y → ¬ descends x y) :
    ¬ heads christ ancestor := fun h => priority _ _ h genealogy

/-- III.8.2, ad 3. The reply contrasts taking bodily material from an ancestor with communicating immortal bodily life to that ancestor. A relation of dependence in one respect can run in the opposite direction in another. -/
theorem the_direction_of_material_descent_can_be_reversed_for_the_gift_of_immortal_life
    {P : Type}
    (christ ancestor : P)
    (materialFrom lifeFrom : P → P → Prop)
    (descent : materialFrom christ ancestor)
    (risen : lifeFrom ancestor christ)
    (ancestry : ¬ materialFrom ancestor christ) :
    (materialFrom christ ancestor ∧ lifeFrom ancestor christ) ∧ ¬ (∀ x y, lifeFrom x y → materialFrom x y) := ⟨⟨descent,risen⟩,fun all => ancestry (all _ _ risen)⟩

/-- III.8.2, s. c.. Philippians 3:21 describes the transformation of the body of lowliness. Reading that transformation as an effect sourced in Christ gives an instance that purely inward effects cannot exhaust. -/
theorem pauls_promised_conformation_of_a_body_to_christs_glory_supplies_a_bodily_effect
    {B : Type}
    (body : B)
    (transformed bodilyEffect purelyInward : B → Prop)
    (paul : transformed body)
    (reading : ∀ b, transformed b → bodilyEffect b)
    (distinction : ∀ b, bodilyEffect b → ¬ purelyInward b) :
    bodilyEffect body ∧ ¬ purelyInward body := ⟨reading _ paul,distinction _ (reading _ paul)⟩

/-- III.8.3, arg. 1. The objection treats present absence of faith as excluding membership without qualification. The conclusion requires that denial of any relation to the body. -/
theorem a_person_wholly_outside_membership_would_refute_universal_headship_if_only_members_can_be_headed
    {P : Type}
    (unbeliever : P)
    (belongs headed : P → Prop)
    (outside : ¬ belongs unbeliever)
    (relation : ∀ p, headed p → belongs p) :
    ¬ (∀ p, headed p) := fun all => outside (relation _ (all _))

/-- III.8.3, arg. 2. Ephesians 5 describes the Church to be presented spotless. Treating that condition as necessary already for present headship conflicts with a believer still affected by sin. -/
theorem applying_the_spotless_description_of_the_glorious_church_to_each_believers_present_state_would_exclude_a_sinner
    {P : Type}
    (believer : P)
    (stained headed : P → Prop)
    (presentFault : stained believer)
    (reading : ∀ p, headed p → ¬ stained p) :
    ¬ (∀ p, headed p) := fun all => reading _ (all _) presentFault

/-- III.8.3, arg. 3. The legal rites are shadows in the readings of Colossians and Hebrews. Only an exclusive choice between the sign and its referent would exclude the patriarchs from Christ’s body. -/
theorem the_objection_from_shadow_and_body_requires_former_service_of_the_figure_to_exclude_relation_to_the_reality
    {P : Type}
    (patriarch : P)
    (servesFigure reachesChrist belongs : P → Prop)
    (hebrews : servesFigure patriarch)
    (separation : ∀ p, servesFigure p → ¬ reachesChrist p)
    (memberRule : ∀ p, belongs p → reachesChrist p) :
    ¬ belongs patriarch := fun m => separation _ hebrews (memberRule _ m)

/-- III.8.3, ad 3. Aquinas uses the identity of intentional movement toward an image as image and toward its referent. His membership conclusion requires the further rule concerning faith and charity. -/
theorem the_patriarchs_faith_can_reach_the_same_christ_by_rites_they_took_as_figures_of_him
    {P I : Type}
    (patriarch christ : P)
    (rite : I)
    (represents : I → P)
    (trustsThrough : P → I → Prop)
    (trusts loves : P → P → Prop)
    (belongs : P → Prop)
    (oldLaw : trustsThrough patriarch rite)
    (figure : represents rite = christ)
    (intentional : ∀ p i, trustsThrough p i → trusts p (represents i))
    (charity : loves patriarch christ)
    (membership : ∀ p, trusts p christ → loves p christ → belongs p) :
    trusts patriarch christ ∧ belongs patriarch := by
  have h : trusts patriarch christ := figure ▸ intentional _ _ oldLaw
  exact ⟨h,membership _ h charity⟩

/-- III.8.3, s. c.. First Timothy distinguishes all and especially the faithful. First John extends propitiation beyond the speaker’s own group. The inference concerns the scope of the head relation and leaves its degrees open. -/
theorem the_scope_of_propitiation_in_first_john_supports_universal_headship_with_a_further_relational_premise
    {P : Type}
    (benefitOfPropitiation relationToHead : P → Prop)
    (john : ∀ p, benefitOfPropitiation p)
    (office : ∀ p, benefitOfPropitiation p → relationToHead p) :
    ∀ p, relationToHead p := fun p => office p (john p)

/-- III.8.4, arg. 1. Hebrews says that the Son assumed Abraham’s seed. The objection requires sameness of species, rather than a more general likeness, for every relation to a head. -/
theorem the_objection_from_hebrews_excludes_angelic_headship_only_if_every_member_must_share_the_heads_species
    {P : Type}
    (christ angel : P)
    (sameSpecies headOf : P → P → Prop)
    (different : ¬ sameSpecies christ angel)
    (rule : ∀ x y, headOf x y → sameSpecies x y) :
    ¬ headOf christ angel := fun h => different (rule _ _ h)

/-- III.8.4, ad 1. In the reply spiritual receptivity pertains primarily to the soul. The narrower species difference can therefore coexist with the broader conformity relevant to the proposed relation. -/
theorem the_rational_soul_can_share_a_generic_likeness_with_an_angel_without_sharing_a_bodily_species
    {P : Type}
    (christ angel : P)
    (rational : P → Prop)
    (conforms sameSpecies : P → P → Prop)
    (spirits : rational christ ∧ rational angel)
    (genericRule : ∀ x y, rational x → rational y → conforms x y)
    (species : ¬ sameSpecies christ angel) :
    (conforms christ angel ∧ ¬ sameSpecies christ angel) ∧ ¬ (∀ x y, conforms x y → sameSpecies x y) := by
  have h := genericRule _ _ spirits.1 spirits.2
  exact ⟨⟨h,species⟩,fun all => species (all _ _ h)⟩

/-- III.8.4, arg. 2. The objection uses vision in contrast to faith from 2 Corinthians and treats the pilgrim description as exhaustive of Church membership. -/
theorem defining_the_church_only_as_the_congregation_of_believers_on_the_way_would_exclude_the_angels_who_see
    {P : Type}
    (angel : P)
    (sees walksByFaith member headed : P → Prop)
    (vision : sees angel)
    (exclusion : ∀ p, sees p → ¬ walksByFaith p)
    (definitionOnWay : ∀ p, member p → walksByFaith p)
    (scope : ∀ p, headed p → member p) :
    ¬ headed angel := fun h => exclusion _ vision (definitionOnWay _ (scope _ h))

/-- III.8.4, ad 2. Those who see are counted in the Church in the homeland. The unity of the end supplies membership, and Christ’s headship extends to both angelic and human members attaining it. -/
theorem a_single_head_can_preside_over_the_congregations_of_pilgrims_and_of_those_who_enjoy_fruition
    {B E : Type}
    (endOf : B → E)
    (fruition : E)
    (human angel member headed : B → Prop)
    (destiny : ∀ b, human b ∨ angel b → endOf b = fruition)
    (unity : ∀ b, endOf b = fruition → member b)
    (headship : ∀ b, member b → headed b) :
    (∀ b, human b → headed b) ∧ (∀ b, angel b → headed b) := Aquinas.HeadAndMembers.different_natures_can_share_one_end_and_head human angel endOf fruition member headed destiny unity headship

/-- III.8.4, arg. 3. The objection extends Augustine’s likeness of bodily cause to bodily effect into an unrestricted scope condition for the humanity’s efficacy. -/
theorem assigning_every_effect_of_the_incarnate_word_to_body_alone_would_exclude_influence_on_an_angel
    {P : Type}
    (angel : P)
    (bodily influenced : P → Prop)
    (incorporeal : ¬ bodily angel)
    (restriction : ∀ p, influenced p → bodily p) :
    ¬ influenced angel := fun h => incorporeal (restriction _ h)

/-- III.8.4, ad 3. A bodily agent’s ordinary likeness to its effect does not exhaust the effects of a united instrument. The spiritual principal supplies the enabling condition for the effect on the angel. -/
theorem the_humanity_joined_to_the_word_can_be_instrumental_in_an_effect_beyond_its_bodily_likeness
    {A P : Type}
    (humanity : A)
    (angel : P)
    (joined : A → Prop)
    (spirituallyReached bodily : P → Prop)
    (actsOn : A → P → Prop)
    (union : joined humanity)
    (angelic : spirituallyReached angel ∧ ¬ bodily angel)
    (instrument : ∀ a p, joined a → spirituallyReached p → actsOn a p) :
    actsOn humanity angel ∧ ¬ (∀ p, actsOn humanity p → bodily p) := by
  have h := instrument _ _ union angelic.1
  exact ⟨h,fun all => angelic.2 (all _ h)⟩

/-- III.8.4, s. c.. Colossians 2 names principality and power. Aquinas extends its conclusion to the other angels on the same ground, a generalization beyond the two named orders. -/
theorem extending_colossians_to_the_other_orders_requires_the_same_ground_of_headship_to_hold_in_them
    {O : Type}
    (principality power : O)
    (headed angelic sameGround : O → Prop)
    (colossians : headed principality ∧ headed power)
    (extension : ∀ orderName, angelic orderName → sameGround orderName)
    (reason : ∀ orderName, sameGround orderName → headed orderName) :
    (headed principality ∧ headed power) ∧ (∀ orderName, angelic orderName → headed orderName) := ⟨colossians,fun orderName h => reason orderName (extension orderName h)⟩

end Aquinas.TheHeadAndTheDifferentRecipientsOfItsInfluence
