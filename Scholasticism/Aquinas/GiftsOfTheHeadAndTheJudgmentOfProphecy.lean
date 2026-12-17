import Scholasticism.Lombard.FullnessAndScopeOfWisdomArguments
import Scholasticism.Aquinas.ParticipationVirtueAndTheProperObjectOfHope

namespace Aquinas.GiftsOfTheHeadAndTheJudgmentOfProphecy

/-- III.7.5, arg. 1. The objection infers the absence of gifts from sufficiency of the virtues. It needs an exclusively remedial purpose for the gifts. -/
theorem understanding_the_gifts_only_as_supplies_for_deficiency_would_exclude_them_from_perfected_virtues
    {V : Type}
    (virtue needsHelp giftAssists : V → Prop)
    (perfect : ∀ v, virtue v → ¬ needsHelp v)
    (remedial : ∀ v, giftAssists v → needsHelp v) :
    ¬ (∃ v, virtue v ∧ giftAssists v) := fun ⟨v,h,g⟩ => perfect v h (remedial v g)

/-- III.7.5, arg. 2. The objection reads the psalm’s giver as possessing what a recipient would lack. Exclusion follows only within the same respect and under the same account of receiving. -/
theorem giving_to_others_would_exclude_reception_if_the_same_respect_always_governed_both
    {G : Type}
    (gift : G)
    (gives has lacks receives : G → Prop)
    (psalm : gives gift)
    (giving : ∀ g, gives g → has g)
    (taking : ∀ g, receives g → lacks g)
    (contrary : ∀ g, has g → ¬ lacks g) :
    ¬ receives gift := fun r => contrary _ (giving _ psalm) (taking _ r)

/-- III.7.5, arg. 3. The objection counts intellectual gifts with the wayfarer’s contemplation. A rule making that their only possible mode of exercise is indispensable. -/
theorem excluding_wisdom_and_counsel_from_the_blessed_requires_restricting_every_exercise_of_these_gifts_to_the_way
    {G : Type}
    (counsel wisdom : G)
    (intellectual held : G → Prop)
    (wayAlone inGlory : Prop)
    (kinds : intellectual counsel ∧ intellectual wisdom)
    (restriction : ∀ g, intellectual g → held g → wayAlone)
    (attained : inGlory)
    (excludes : inGlory → ¬ wayAlone) :
    ¬ held counsel ∧ ¬ held wisdom := ⟨fun c => excludes attained (restriction _ kinds.1 c),fun w => excludes attained (restriction _ kinds.2 w)⟩

/-- III.7.5, s. c.. The gloss assigns the women to the Spirit’s gifts and their one man to Christ. A conclusion for every gift requires that the figures cover the gifts under consideration. -/
theorem the_seven_figures_in_isaiah_support_the_seven_gifts_only_under_the_glosss_correspondences
    {W G : Type}
    (represents : W → G → Prop)
    (takesHold : W → Prop)
    (belongsToChrist : G → Prop)
    (figures : ∀ g, ∃ w, represents w g)
    (isaiah : ∀ w, takesHold w)
    (gloss : ∀ w g, represents w g → takesHold w → belongsToChrist g) :
    ∀ g, belongsToChrist g := fun g => (figures g).elim fun w h => gloss w g h (isaiah w)

/-- III.7.5, ad 3. The reply retains a kind of knowledge of the way alongside vision, and further allows a mode of the gifts in glory. The simultaneous states refute the exclusion on which the objection relied. -/
theorem possessing_the_wayfarers_knowledge_besides_vision_blocks_the_exclusion_of_every_wayfarers_gift
    {P : Type}
    (christ : P)
    (seesEnd knowsAsWayfarer : P → Prop)
    (comprehensor : seesEnd christ)
    (viator : knowsAsWayfarer christ) :
    (seesEnd christ ∧ knowsAsWayfarer christ) ∧ ¬ (∀ p, seesEnd p → ¬ knowsAsWayfarer p) := ⟨⟨comprehensor,viator⟩,fun all => all _ comprehensor viator⟩

/-- III.7.6, arg. 1. The objection ranks hope by its good object and fear by its evil object. Its conclusion requires a principle of possession beyond the ranking. -/
theorem the_absence_of_hope_excludes_fear_only_if_possessing_the_lesser_requires_possessing_the_higher
    {V : Type}
    (hope fear : V)
    (outranks : V → V → Prop)
    (possessed : V → Prop)
    (comparison : outranks hope fear)
    (transfer : ∀ x y, outranks x y → possessed y → possessed x)
    (noHope : ¬ possessed hope) :
    ¬ possessed fear := fun h => noHope (transfer _ _ comparison h)

/-- III.7.6, arg. 2. Aquinas reports an argument from chaste and servile fear. If every act of the gift feared one of these evils, the impossibility of personal fault would exclude the gift. -/
theorem excluding_both_separation_and_punishment_for_ones_own_sin_removes_the_two_evils_specified_in_the_objection
    (gift separation punishment ownSin : Prop)
    (alternatives : gift → separation ∨ punishment)
    (first : separation → ownSin)
    (second : punishment → ownSin)
    (impeccable : ¬ ownSin) :
    ¬ gift := fun g => impeccable ((alternatives g).elim first second)

/-- III.7.6, arg. 3. First John 4:18 and Ephesians 3:19 are combined. The inclusion of the gift under the unqualified fear allegedly expelled is a further interpretive premise. -/
theorem reading_first_john_as_excluding_every_kind_of_fear_would_exclude_the_gift_with_servile_fear
    {F : Type}
    (gift : F)
    (fear expelled : F → Prop)
    (perfectLove : Prop)
    (ephesians : perfectLove)
    (john : ∀ f, perfectLove → fear f → expelled f)
    (extension : fear gift) :
    expelled gift := john _ ephesians extension

/-- III.7.6, s. c.. The antecedent received from Isaiah 11:3 concerns the spirit of the fear of the Lord. Receiving that fullness suffices for attribution of the gift; it imposes no distinct premise about guilt. -/
theorem isaiahs_filling_by_the_spirit_of_fear_attributes_the_gift_without_naming_a_punishment_to_be_feared
    {P : Type}
    (christ : P)
    (filled possesses : P → Prop)
    (isaiah : filled christ)
    (fullness : ∀ p, filled p → possesses p) :
    ∃ p, filled p ∧ possesses p := ⟨christ,isaiah,fullness _ isaiah⟩

/-- III.7.7, arg. 1. The objection from 1 Corinthians 12 assumes each charism is possessed only in the partial way in which other people receive different gifts. -/
theorem particular_distribution_among_recipients_excludes_charisms_from_the_one_with_fullness_only_if_all_receipt_is_partial
    {G : Type}
    (charism held : G → Prop)
    (onlyPartial full : Prop)
    (john : full)
    (contrary : full → ¬ onlyPartial)
    (distribution : ∀ g, charism g → held g → onlyPartial) :
    ¬ (∃ g, charism g ∧ held g) := fun ⟨g,c,h⟩ => contrary john (distribution g c h)

/-- III.7.7, arg. 2. The inference from 1 Corinthians 1 must carry divine power and wisdom over to the human subject as its due before it can exclude a gratuitous gift. -/
theorem calling_christ_divine_power_and_wisdom_makes_the_charisms_due_only_if_that_entitlement_transfers_to_the_human_recipient
    (divineWisdom dueToHuman freeGift : Prop)
    (paul : divineWisdom)
    (transfer : divineWisdom → dueToHuman)
    (gratuitous : freeGift → ¬ dueToHuman) :
    ¬ freeGift := fun g => gratuitous g (transfer paul)

/-- III.7.7, arg. 3. The objection observes that exercise of every language is unreported, invokes the hidden treasure of Sirach 20, and infers nonpossession. It relies on both a historical closure premise and an account of usefulness. -/
theorem the_objection_about_tongues_requires_unreported_use_to_amount_to_absence_of_a_useful_gift
    {G : Type}
    (tongues : G)
    (held useful used narrated : G → Prop)
    (silence : ¬ narrated tongues)
    (recorded : ∀ g, used g → narrated g)
    (benefit : ∀ g, held g → useful g)
    (test : ∀ g, useful g → used g) :
    ¬ held tongues := fun h => silence (recorded _ (test _ (benefit _ h)))

/-- III.7.7, s. c.. Augustine describes all five senses in the head, although touch extends into the other members. Aquinas transfers the extent of the head’s complement to the gifts; the formal correspondence is a premise. -/
theorem augustines_head_and_members_analogy_requires_a_corresponding_sense_for_each_gift_transferred_to_the_head
    {G S : Type}
    (corresponds : G → S)
    (inHead : S → Prop)
    (givenToChrist : G → Prop)
    (head : ∀ s, inHead s)
    (analogy : ∀ g, inHead (corresponds g) → givenToChrist g) :
    ∀ g, inHead (corresponds g) ∧ givenToChrist g := fun g => ⟨head _,analogy g (head _)⟩

/-- III.7.7, ad 1. The other saints receive particular efficacy for manifestations of faith. Lombard’s comparison of their measured participation with the head’s can be applied without identifying the two gifts. The united instrument’s wider efficacy supplies the further Aquinas premise. -/
theorem a_measured_share_in_a_gift_like_the_heads_can_be_real_while_the_gifts_differ_in_extent
    {G A : Type}
    (head member : G)
    (like : G → G → Prop)
    (measured : G → Prop)
    (enables : G → A → Prop)
    (work : A)
    (received : like member head)
    (limited : measured member)
    (fullness : ¬ measured head)
    (universal : ∀ a, enables head a)
    (oneMissing : ¬ enables member work) :
    (like member head ∧ member ≠ head) ∧ (enables head work ∧ ¬ enables member work) := ⟨Lombard.the_members_can_receive_similar_grace_without_possessing_the_heads_identical_gift head member like measured received limited fullness,universal _,oneMissing⟩

/-- III.7.7, ad 2. Aquinas restricts the title divine power and wisdom to the eternal Son as divine, while the possession of grace concerns his humanity. Giving and receiving in different respects are compatible. -/
theorem the_giver_of_grace_can_receive_it_in_another_nature_without_the_two_roles_becoming_incompatible
    {R : Type}
    (divine human : R)
    (giver receiver : R → Prop)
    (bestows : giver divine)
    (participates : receiver human)
    (sameRespect : ∀ r, giver r → ¬ receiver r) :
    (giver divine ∧ receiver human) ∧ divine ≠ human := ⟨⟨bestows,participates⟩,fun e => sameRespect _ bestows (e ▸ participates)⟩

/-- III.7.8, arg. 1. Numbers 12 describes dreams and visions. Applying that distinction as a universal definition would exclude someone with an openly known object. -/
theorem the_objection_from_numbers_excludes_prophecy_only_if_every_prophetic_knower_knows_obscurely
    {P : Type}
    (christ : P)
    (prophet obscure clear : P → Prop)
    (perfectKnowledge : clear christ)
    (exclusive : ∀ p, clear p → ¬ obscure p)
    (universal : ∀ p, prophet p → obscure p) :
    ¬ prophet christ := fun h => exclusive _ perfectKnowledge (universal _ h)

/-- III.7.8, ad 1. The two passages together refute a putative definition of prophecy requiring an enigma in every case. The possible role of the imagination in Christ is a separate reply. -/
theorem moses_is_a_prophet_in_deuteronomy_while_numbers_denies_the_enigmatic_mode_of_his_knowledge
    {P : Type}
    (moses : P)
    (prophet openly enigmatic : P → Prop)
    (deuteronomy : prophet moses)
    (numbers : openly moses)
    (mode : ∀ p, openly p → ¬ enigmatic p) :
    (prophet moses ∧ ¬ enigmatic moses) ∧ ¬ (∀ p, prophet p → enigmatic p) := ⟨⟨deuteronomy,mode _ numbers⟩,fun all => mode _ numbers (all _ deuteronomy)⟩

/-- III.7.8, arg. 2. The objection treats the prophet as lacking the present knowledge of what he speaks about, just as the believer does not see and the one hoping lacks possession. -/
theorem prophecy_would_be_excluded_with_faith_if_the_announced_thing_had_to_be_remote_from_the_speakers_own_knowledge
    {O : Type}
    (knows prophesies : O → Prop)
    (sight : ∀ x, knows x)
    (analogy : ∀ x, prophesies x → ¬ knows x) :
    ¬ (∃ x, prophesies x) := fun ⟨x,p⟩ => analogy x p (sight x)

/-- III.7.8, arg. 3. The objection transfers the rank of Moses as wayfarer to every prophet. Its proposed conclusion depends on the kind of inferiority being compared. -/
theorem ranking_every_prophet_below_an_angel_in_knowledge_would_conflict_with_limiting_christs_inferiority_to_suffering
    {P : Type}
    (christ : P)
    (prophet lowerInKnowledge : P → Prop)
    (hebrews : ¬ lowerInKnowledge christ)
    (ranking : ∀ p, prophet p → lowerInKnowledge p) :
    ¬ prophet christ := fun h => hebrews (ranking _ h)

/-- III.7.8, ad 3. Angelic superiority is stated relative to a prophet who is a wayfarer only. Christ’s possession of vision prevents him from instantiating that restriction. -/
theorem the_rank_of_a_pure_wayfarer_cannot_be_extended_to_a_prophet_who_is_also_a_comprehensor
    {P : Type}
    (christ : P)
    (wayfarer comprehensor pureWayfarer : P → Prop)
    (twoStates : wayfarer christ ∧ comprehensor christ)
    (solely : ∀ p, pureWayfarer p → ¬ comprehensor p) :
    wayfarer christ ∧ ¬ pureWayfarer christ := ⟨twoStates.1,fun p => solely _ p twoStates.2⟩

/-- III.7.8, s. c.. The counterauthority combines the promised prophet raised from his brothers and Christ’s application of the saying about a prophet’s own country. The identification of the promised individual is explicit in the reading. -/
theorem identifying_christs_person_as_the_one_promised_in_deuteronomy_gives_him_the_title_prophet
    {P : Type}
    (promised christ : P)
    (raisedFromBrothers prophet appliesSaying : P → Prop)
    (promise : raisedFromBrothers promised ∧ prophet promised)
    (reading : promised = christ)
    (gospel : appliesSaying christ) :
    raisedFromBrothers christ ∧ prophet christ ∧ appliesSaying christ := ⟨reading ▸ promise.1,reading ▸ promise.2,gospel⟩

end Aquinas.GiftsOfTheHeadAndTheJudgmentOfProphecy
