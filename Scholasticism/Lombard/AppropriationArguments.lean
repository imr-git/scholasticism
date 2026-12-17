import Scholasticism.Lombard.RelationalReferenceArguments
namespace Lombard

/-- I.31.1, Quibusdam videtur. The negative account excludes both excess and deficiency. -/
theorem the_two_exclusions_recover_equality_of_measure
    (fatherDegree sonDegree : Nat)
    (noExcess : sonDegree ≤ fatherDegree)
    (noDeficiency : fatherDegree ≤ sonDegree) :
    fatherDegree = sonDegree := by
  omega

/-- I.31.4, Exemplum ponit. Qualified unity of composition does not entail one nature of its components. -/
theorem one_human_composite_does_not_equate_body_and_soul_in_nature {Part Nature Composite : Type}
    (body soul : Part)
    (forms : Part → Composite)
    (nature : Part → Nature)
    (sameHuman : forms body = forms soul)
    (different : nature body ≠ nature soul) :
    ¬ (∀ a b, forms a = forms b → nature a = nature b) := by
  intro unqualified
  exact different (unqualified body soul sameHuman)

/-- I.32.3. The Son acts by his own possessed nature and receives that nature from the Father. -/
theorem wise_through_oneself_need_not_mean_having_wisdom_from_oneself {Person : Type}
    (son : Person)
    (wiseThroughSelf fromAnother underived : Person → Prop)
    (intrinsic : wiseThroughSelf son)
    (origin : fromAnother son)
    (exclusion : ∀ p, underived p → ¬ fromAnother p) :
    ¬ (∀ p, wiseThroughSelf p → underived p) := by
  intro equivalent
  exact exclusion son (equivalent son intrinsic) origin

/-- I.32.6 §§1–3. Lombard excludes the error while withholding a full solution. -/
theorem qualified_love_through_the_spirit_excludes_the_exclusive_causal_reading
    (intrinsically throughGift onlyThroughGift : Prop)
    (ownLove : intrinsically)
    (throughTheGift : throughGift)
    (exclusive : onlyThroughGift → ¬ intrinsically) :
    throughGift ∧ ¬ onlyThroughGift := by
  exact ⟨throughTheGift, fun h => exclusive h ownLove⟩

/-- I.31 c.2. Hilary joins the relation of image to its original with equality in what the perfect image manifests. SCTA pll1d31c2-d1e3588. -/
theorem being_someones_image_presupposes_a_distinction_from_the_original_it_manifests {Person Nature : Type}
    (son father : Person)
    (imageOf : Person → Person → Prop)
    (nature : Person → Nature)
    (image : imageOf son father)
    (other : ∀ x, ¬ imageOf x x)
    (perfection : ∀ x y, imageOf x y → nature x = nature y) :
    son ≠ father ∧ nature son = nature father := by
  refine ⟨?_, perfection son father image⟩
  intro same
  subst father
  exact other son image

/-- I.31 cc.3–4. Lombard explains a proposed appropriation while preserving the common divinity of the persons. SCTA pll1d31c3-d1e3504, pll1d31c4-d1e3644. -/
theorem the_fathers_lack_of_a_source_and_the_unity_of_those_from_him_allow_the_appropriation {Person Nature : Type}
    (father : Person)
    (nature : Person → Nature)
    (fromEternally : Person → Person → Prop)
    (withoutSource : ∀ p, ¬ fromEternally father p)
    (consubstantial : ∀ p, fromEternally p father → nature p = nature father) :
    ¬ (∃ p, fromEternally father p) ∧ ¬ (∃ p, fromEternally p father ∧ nature p ≠ nature father) := by
  exact ⟨fun ⟨p, h⟩ => withoutSource p h, fun ⟨p, h, alien⟩ => alien (consubstantial p h)⟩

/-- I.31 c.6. Lombard calls the Spirit their concord because their reciprocal love has the same personal principle. SCTA pll1d31c6-d1e3504. -/
theorem the_same_personal_love_can_ground_the_concord_of_father_and_son {Person : Type}
    (father son spirit : Person)
    (loveBy : Person → Person → Person)
    (isBond : Person → Person → Person → Prop)
    (outgoing : loveBy father son = spirit)
    (returning : loveBy son father = spirit)
    (concord : ∀ p x y, loveBy x y = p → loveBy y x = p → isBond p x y) :
    isBond spirit father son ∧ loveBy father son = loveBy son father := by
  exact ⟨concord spirit father son outgoing returning, outgoing.trans returning.symm⟩

/-- I.31 c.2. Hilary rejects a second unbegotten principle while preserving the Son’s divine nature. SCTA pll1d31c2-d1e3619. -/
theorem the_uniqueness_of_an_underived_source_excludes_a_second_underived_son {Person Nature : Type}
    (father son : Person)
    (underived : Person → Prop)
    (nature : Person → Nature)
    (persons : father ≠ son)
    (source : underived father)
    (monarchy : ∀ p q, underived p → underived q → p = q)
    (divinity : nature son = nature father) :
    ¬ underived son ∧ (∃ p q, nature p = nature q ∧ underived p ∧ ¬ underived q) := by
  have derived : ¬ underived son := fun second => persons (monarchy father son source second)
  exact ⟨derived, ⟨father, son, divinity.symm, source, derived⟩⟩

/-- I.31 c.4. Hilary explains the synodal terminology as a defense against reducing the persons to three names. SCTA pll1d31c4-d1e3649. -/
theorem the_synods_three_substances_can_express_distinct_subsistences_without_three_natures {Expression Sense : Type}
    (latinPersons greekHypostases latinSubstance : Expression)
    (subsistent nature : Sense)
    (sense : Expression → Sense)
    (greek : sense greekHypostases = subsistent)
    (translation : sense latinPersons = sense greekHypostases)
    (latin : sense latinSubstance = nature)
    (different : subsistent ≠ nature) :
    sense greekHypostases = sense latinPersons ∧ sense greekHypostases ≠ sense latinSubstance := by
  obtain ⟨_, separate⟩ := translating_the_plural_hypostases_preserves_the_distinction_from_ousia latinPersons greekHypostases latinSubstance subsistent nature sense greek translation latin different
  exact ⟨translation.symm, fun same => separate (translation.trans same)⟩

/-- I.31 c.2. Lombard distinguishes Hilary’s use of the common term from an invariant definition. SCTA pll1d31c2-d1e3607. -/
theorem the_appropriation_of_eternity_to_the_father_cannot_convert_eternity_into_lack_of_origin {Person : Type}
    (father son : Person)
    (everlasting born unbegotten : Person → Prop)
    (appropriation : unbegotten father)
    (coeternity : everlasting son)
    (birth : born son)
    (opposition : ∀ p, unbegotten p → ¬ born p) :
    unbegotten father ∧ ¬ (∀ p, everlasting p → unbegotten p) := by
  exact ⟨appropriation, eternity_of_a_begotten_son_excludes_identifying_eternity_with_being_unbegotten son everlasting born unbegotten coeternity birth opposition⟩

/-- I.32 c.2. Augustine excludes both generation and creation of the Father by begotten Wisdom. SCTA pl-l1d32c2-d1e3507. -/
theorem wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode
    (dependsForWisdom dependsForBeing generatedByWisdom madeByWisdom : Prop)
    (simplicity : dependsForWisdom → dependsForBeing)
    (modes : dependsForBeing → generatedByWisdom ∨ madeByWisdom)
    (noGenerator : ¬ generatedByWisdom)
    (noMaker : ¬ madeByWisdom) :
    ¬ dependsForBeing ∧ ¬ dependsForWisdom := by
  have independent : ¬ dependsForBeing := fun h => (modes h).elim noGenerator noMaker
  exact ⟨independent, fun h => independent (simplicity h)⟩

/-- I.31 c.3. Lombard states the precise difficulty created by attributing essential unity to the Father. SCTA pll1d31c3-d1e3501. -/
theorem the_sons_possession_of_essential_unity_excludes_the_exclusive_reading_of_its_appropriation_to_the_father {Person : Type}
    (father son : Person)
    (hasUnity : Person → Prop)
    (common : ∀ p, hasUnity p)
    (distinction : son ≠ father) :
    hasUnity father ∧ ¬ (∀ p, hasUnity p → p = father) := by
  exact ⟨common father, fun exclusive => distinction (exclusive son (common son))⟩

/-- I.31. Lombard distinguishes being equal to from having one’s equality from another. SCTA pll1d31c2-d1e3572. -/
theorem the_images_received_equality_is_reciprocal_in_perfection_and_asymmetric_in_its_origin {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (equalInPerfection receivesFrom : Person → Person → Prop)
    (shared : nature father = nature son)
    (ground : ∀ x y, nature x = nature y → equalInPerfection x y)
    (origin : receivesFrom son father)
    (underived : ¬ receivesFrom father son) :
    (equalInPerfection son father ∧ equalInPerfection father son) ∧ (receivesFrom son father ∧ ¬ receivesFrom father son) := by
  have equality := reciprocal_equality_has_one_essential_ground father son nature equalInPerfection shared ground
  exact ⟨equality, origin, underived⟩

/-- I.31 c.4. Augustine's interpretation of the unqualified neuter `unum`
for subjects in the comparison under discussion. The nature can be a common
human kind in the Pauline example; Lombard reads John of the one divine essence.
SCTA pll1d31c4-d1e3501 and pll1d31c4-d1e3504. -/
def UnqualifiedUnity {Subject Nature : Type} (nature : Subject → Nature)
    (inAccord : Subject → Subject → Prop) (x y : Subject) : Prop :=
  nature x = nature y ∧ inAccord x y

/-- I.31. Augustine restricts the unqualified neuter to a shared nature without disagreement in the respect considered. SCTA pll1d31c4-d1e3504. -/
theorem the_unqualified_unum_requires_concord_as_well_as_a_common_nature {Subject Nature : Type}
    (paul apollos dissenter : Subject)
    (nature : Subject → Nature)
    (inAccord : Subject → Subject → Prop)
    (common : nature paul = nature apollos)
    (work : inAccord paul apollos)
    (human : nature paul = nature dissenter)
    (disagreement : ¬ inAccord paul dissenter) :
    UnqualifiedUnity nature inAccord paul apollos ∧ ¬ UnqualifiedUnity nature inAccord paul dissenter ∧ ¬ (∀ x y, nature x = nature y → UnqualifiedUnity nature inAccord x y) := by
  exact ⟨⟨common, work⟩, fun h => disagreement h.2, fun all => disagreement (all paul dissenter human).2⟩

/-- I.31. John 10:30. Augustine assigns the neuter predicate to the shared nature and the plural verb to the personally distinct Father and Son. SCTA pll1d31c4-d1e3589. -/
theorem augustines_two_clauses_in_john_exclude_both_divided_divinity_and_a_single_person {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (inAccord : Person → Person → Prop)
    (unum : UnqualifiedUnity nature inAccord father son)
    (sumus : ¬ (∃ only, father = only ∧ son = only)) :
    (nature father = nature son ∧ inAccord father son) ∧ father ≠ son ∧ ¬ (∀ x y, x ≠ y → nature x ≠ nature y) := by
  have distinct : father ≠ son := fun same => sumus ⟨son, same, rfl⟩
  have unity : nature father = nature son ∧ inAccord father son := unum
  exact ⟨unity, distinct, enumerable_personal_distinction_need_not_be_a_difference_of_individual_divine_natures father son nature distinct unity.1⟩

/-- I.31. Hilary distinguishes the one essential divine name from the two personal subjects it names. SCTA pll1d31c4-d1e3669. -/
theorem sharing_the_divine_name_does_not_determine_a_single_personal_bearer_in_hilarys_account {Person Nature Name : Type}
    (father son : Person)
    (nature : Person → Nature)
    (essentialName : Nature → Name)
    (subjects : father ≠ son)
    (shared : nature father = nature son) :
    essentialName (nature father) = essentialName (nature son) ∧ ¬ (∃ identify : Name → Person, identify (essentialName (nature father)) = father ∧ identify (essentialName (nature son)) = son) := by
  have title := congrArg essentialName shared
  refine ⟨title, ?_⟩
  rintro ⟨identify, first, second⟩
  exact subjects (first.symm.trans ((congrArg identify title).trans second))

/-- I.31 c.4. Two small semantic counterexamples to drawing both aspects of
Augustine's reading from either word alone. SCTA pll1d31c4-d1e3589. -/
theorem neither_word_in_john_by_itself_excludes_both_opposed_readings :
    ¬ (∀ x y : Bool, UnqualifiedUnity id (fun _ _ => True) x y → x ≠ y) ∧
    ¬ (∀ x y : Bool, x ≠ y → UnqualifiedUnity id (fun _ _ => True) x y) := by
  constructor
  · intro all
    exact all false false ⟨rfl, True.intro⟩ rfl
  · intro all
    have apart : false ≠ true := by decide
    exact apart (all false true apart).1

/-- I.31. In 1 Corinthians 6:17 Augustine reads one spirit through adhesion and participation in divine truth and beatitude. SCTA pll1d31c4-d1e3523. -/
theorem participation_in_truth_and_beatitude_can_be_called_one_spirit_despite_distinct_natures {Subject Nature Good : Type}
    (human lord : Subject)
    (truth beatitude : Good)
    (nature : Subject → Nature)
    (adheres oneSpirit : Subject → Subject → Prop)
    (participates : Subject → Good → Prop)
    (joined : adheres human lord)
    (gifts : ∀ x, adheres x lord → participates x truth ∧ participates x beatitude)
    (communion : ∀ x, participates x truth → participates x beatitude → oneSpirit x lord)
    (distinct : nature human ≠ nature lord) :
    (participates human truth ∧ participates human beatitude) ∧ oneSpirit human lord ∧ ¬ (∀ x y, oneSpirit x y → nature x = nature y) := by
  have shared := gifts human joined
  have fellowship := communion human shared.1 shared.2
  exact ⟨shared, fellowship, fun all => distinct (all human lord fellowship)⟩

/-- I.31 c.4, Quaracchi I, p. 197, §278. Augustine reports the
Patripassian consequence of identifying Father with Son. The counterexample
tests transfer of personal predicates on the strength of a common nature.
SCTA pll1d31c4-d1e3589 repeats words at the transition to the Arians. -/
theorem personal_identity_would_transfer_the_passion_while_common_nature_alone_does_not {Person Nature : Type}
    (father son : Person) (nature : Person → Nature) (inAccord : Person → Person → Prop)
    (suffered : Person → Prop) (passion : suffered son)
    (unum : UnqualifiedUnity nature inAccord father son)
    (sumus : ¬ (∃ only, father = only ∧ son = only)) :
    (father = son → suffered father) ∧ nature father = nature son ∧
      ¬ (∀ p : Person → Prop, p son → p father) := by
  obtain ⟨⟨oneNature, _⟩, distinct, _⟩ :=
    augustines_two_clauses_in_john_exclude_both_divided_divinity_and_a_single_person father son nature inAccord unum sumus
  refine ⟨fun same => same.symm ▸ passion, oneNature, ?_⟩
  intro transfer
  exact distinct (transfer (fun person => person = son) rfl)

/-- I.31. In his interpretation of Hilary’s use in the Gift, Augustine describes the Spirit’s largesse as received according to each creature’s capacity. A case of unequal capacities demonstrates the scope of that qualification. SCTA pll1d31c2-d1e3539. -/
theorem a_difference_in_recipients_capacity_need_not_divide_the_spirit_given_in_hilarys_appropriation {Recipient Gift : Type}
    (first second : Recipient)
    (spirit : Gift)
    (received : Recipient → Gift)
    (capacity share : Recipient → Nat)
    (one : received first = spirit ∧ received second = spirit)
    (unequal : capacity first < capacity second)
    (filled : share first = capacity first ∧ share second = capacity second) :
    share first < share second ∧ first ≠ second ∧ received first = received second ∧ ¬ (∀ x y, received x = received y → share x = share y) := by
  have graded : share first < share second := by rw [filled.1, filled.2]; exact unequal
  have comparison := different_shares_of_created_gifts_can_accompany_one_personal_gift first second spirit received share one.1 one.2 (Nat.ne_of_lt graded)
  exact ⟨graded, comparison⟩

/-- I.31. Augustine immediately combines the triad of unity, equality, and concord with the common eternity, immutability, majesty, and power of all three. SCTA pll1d31c2-d1e3655. -/
theorem shared_essential_perfections_and_exclusive_personal_titles_can_hold_for_all_three_persons {Person Nature Mark : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (absolute : Mark → Nature → Prop)
    (properName : Person → Mark)
    (named : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (substance : nature father = nature son ∧ nature son = nature spirit)
    (proper : properName father ≠ properName son ∧ properName son ≠ properName spirit ∧ properName father ≠ properName spirit) :
    (∀ p q k, absolute k (nature p) ↔ absolute k (nature q)) ∧ (father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit) ∧ ¬ (∃ selectName : Nature → Mark, ∀ p, selectName (nature p) = properName p) := by
  have commonNature : ∀ p, nature p = nature father := by
    intro p
    rcases named p with rfl | rfl | rfl
    · rfl
    · exact substance.1.symm
    · exact (substance.1.trans substance.2).symm
  refine ⟨fun p q k => by rw [commonNature p, commonNature q], ⟨fun eq => proper.1 (congrArg properName eq), fun eq => proper.2.1 (congrArg properName eq), fun eq => proper.2.2 (congrArg properName eq)⟩, ?_⟩
  rintro ⟨selectName, assigns⟩
  exact proper.1 ((assigns father).symm.trans ((congrArg selectName substance.1).trans (assigns son)))

/-- I.31. Hilary places infinity in the eternal one. Augustine cites eternity in the Father, while retaining the words about image and gift. Lombard follows Augustines wording. SCTA pll1d31c2-d1e3501. -/
theorem hilarys_baptismal_triad_and_augustines_citation_agree_in_the_last_two_assignments_while_the_first_words_differ {Witness Phrase : Type}
    (hilary augustine lombard : Witness)
    (infinity eternity : Phrase)
    (first second third : Witness → Phrase)
    (hilarian : first hilary = infinity)
    (augustinian : first augustine = eternity)
    (transmitted : first lombard = first augustine)
    (difference : infinity ≠ eternity)
    (image : second hilary = second augustine ∧ second augustine = second lombard)
    (gift : third hilary = third augustine ∧ third augustine = third lombard) :
    (second hilary = second lombard ∧ third hilary = third lombard) ∧ first lombard = eternity ∧ first hilary ≠ first lombard ∧ ¬ (∀ x y, second x = second y → third x = third y → first x = first y) := by
  have sharedImage := image.1.trans image.2
  have sharedGift := gift.1.trans gift.2
  have readback := transmitted.trans augustinian
  have separate : first hilary ≠ first lombard := fun eq => difference (hilarian.symm.trans (eq.trans readback))
  exact ⟨⟨sharedImage, sharedGift⟩, readback, separate, fun all => separate (all hilary lombard sharedImage sharedGift)⟩

/-- I.31. Augustine says the Son receives from the Father both being and coeternity. Received origin does not imply a temporal interval before the Son. SCTA pll1d31c2-d1e3501. -/
theorem the_sons_receiving_his_eternal_being_from_the_father_does_not_require_a_time_at_which_the_father_lacked_the_son {Person Time : Type}
    (father son : Person)
    (existsAt : Person → Time → Prop)
    (everlasting born unbegotten : Person → Prop)
    (originatesFrom : Person → Person → Prop)
    (appropriation : unbegotten father)
    (birth : born son)
    (origin : originatesFrom son father)
    (share : everlasting son)
    (eternity : ∀ x, everlasting x → (∀ t, existsAt x t))
    (opposition : ∀ p, unbegotten p → ¬ born p) :
    (originatesFrom son father ∧ everlasting son) ∧ ¬ (∃ t, existsAt father t ∧ ¬ existsAt son t) ∧ ¬ (∀ p, everlasting p → unbegotten p) := by
  have prior := the_appropriation_of_eternity_to_the_father_cannot_convert_eternity_into_lack_of_origin father son everlasting born unbegotten appropriation share birth opposition
  refine ⟨⟨origin, share⟩, ?_, prior.2⟩
  intro interval
  obtain ⟨t, _, missing⟩ := interval
  exact missing (eternity son share t)

/-- I.31. Augustine calls the Word the living art in which the reasons of all the things made through him are one. The distinction of works therefore does not imply a plurality of divine arts. SCTA pll1d31c2-d1e3523. -/
theorem the_unvarying_exemplars_in_the_one_living_word_do_not_multiply_the_divine_art_by_the_number_of_works {Work Art : Type}
    (first second : Work)
    (word : Art)
    (madeThrough knownIn : Work → Art → Prop)
    (exemplar : Work → Art)
    (distinct : first ≠ second)
    (works : madeThrough first word ∧ madeThrough second word)
    (reason : ∀ x, madeThrough x word → exemplar x = word)
    (knowledge : ∀ x, madeThrough x word → knownIn x (exemplar x)) :
    (exemplar first = exemplar second ∧ knownIn first word ∧ knownIn second word) ∧ ¬ (∀ x y, exemplar x = exemplar y → x = y) := by
  have firstArt := reason first works.1
  have secondArt := reason second works.2
  have one := firstArt.trans secondArt.symm
  have firstKnown := firstArt ▸ knowledge first works.1
  have secondKnown := secondArt ▸ knowledge second works.2
  exact ⟨⟨one, firstKnown, secondKnown⟩, fun all => distinct (all first second one)⟩

/-- I.31. Hilary opposes creation according to what God wills to the Sons receiving the very nature of the Father by birth. A willed creature need not receive the Fathers nature. SCTA pll1d31c2-d1e3640. -/
theorem genesis_by_natural_birth_and_creation_by_will_do_not_give_all_willed_things_the_nature_of_the_father {Being Nature : Type}
    (father son creature : Being)
    (nature : Being → Nature)
    (birthFrom : Being → Being → Prop)
    (created accordingToWill : Being → Prop)
    (nativity : birthFrom son father)
    (birth : ∀ x y, birthFrom x y → nature x = nature y)
    (work : created creature)
    (choice : ∀ x, created x → accordingToWill x)
    (other : nature creature ≠ nature father) :
    (nature son = nature father ∧ accordingToWill creature) ∧ son ≠ creature ∧ ¬ (∀ x, accordingToWill x → nature x = nature father) := by
  have oneNature := birth son father nativity
  have willed := choice creature work
  exact ⟨⟨oneNature, willed⟩, (fun same => other (same ▸ oneNature)), fun all => other (all creature willed)⟩

/-- I.31. Hilary immediately denies that the Father was unwilling or compelled to beget. The Son is from the Fathers nature without an antecedent divine decision at a time when the Son did not exist. SCTA pll1d31c2-d1e3640. -/
theorem hilarys_willing_generation_does_not_make_the_son_the_product_of_an_antecedent_creative_choice {Time : Type}
    (generation : Time)
    (wills existsSon generates : Time → Prop)
    (priorChoice : Prop)
    (act : generates generation)
    (always : ∀ t, existsSon t)
    (willing : ∀ t, generates t → wills t)
    (antecedent : priorChoice → (∃ t, wills t ∧ ¬ existsSon t)) :
    (wills generation ∧ existsSon generation) ∧ ¬ priorChoice ∧ ¬ (∀ t, generates t → ¬ wills t) := by
  have prior := willing_is_present_without_deliberative_priority wills existsSon generates priorChoice always willing antecedent
  have present := prior.1 generation act
  exact ⟨⟨present, always generation⟩, prior.2, fun law => law generation act present⟩

/-- I.31. Augustines embrace of Father and Image and the gift poured upon creatures refer to the same Spirit under different relations. Aquinas distinguishes mutual enjoyment and our enjoyment through the gift. SCTA pll1d31c2-d1e3539. -/
theorem mutual_joy_and_the_diffusion_of_a_gift_to_creatures_have_distinct_recipients_and_can_both_signify_the_one_spirit {Person Gift : Type}
    (father son recipient : Person)
    (spirit : Gift)
    (joyIn : Person → Person → Gift → Prop)
    (receivedBy : Gift → Person → Prop)
    (reciprocalJoy : joyIn father son spirit ∧ joyIn son father spirit)
    (gift : receivedBy spirit recipient)
    (distinction : recipient ≠ father ∧ recipient ≠ son) :
    (∃ g, joyIn father son g ∧ joyIn son father g ∧ receivedBy g recipient) ∧ ¬ (∀ g r, joyIn father son g → receivedBy g r → r = father ∨ r = son) := by
  refine ⟨⟨spirit, reciprocalJoy.1, reciprocalJoy.2, gift⟩, ?_⟩
  intro rule
  exact (rule spirit recipient reciprocalJoy.1 gift).elim distinction.1 distinction.2

/-- I.32. The objection connects loving, being and a causal reading of by the Spirit. The alleged cause would reverse the order of procession. SCTA pll1d32c6-d1e3501. -/
theorem treating_the_spirit_as_the_source_of_his_principles_being_would_reverse_the_confessed_procession {Person : Type}
    (father son spirit : Person)
    (fromSource : Person → Person → Prop)
    (constitutiveLove : Person → Person → Prop)
    (procession : fromSource spirit father ∧ fromSource spirit son)
    (asymmetry : ∀ x y, fromSource x y → ¬ fromSource y x)
    (conversion : ∀ p, constitutiveLove p spirit → fromSource p spirit) :
    (¬ fromSource father spirit ∧ ¬ fromSource son spirit) ∧ ¬ constitutiveLove father spirit ∧ ¬ constitutiveLove son spirit := by
  have fatherOrigin := asymmetry spirit father procession.1
  have sonOrigin := asymmetry spirit son procession.2
  exact ⟨⟨fatherOrigin, sonOrigin⟩, (fun depends => fatherOrigin (conversion father depends)), fun depends => sonOrigin (conversion son depends)⟩

/-- I.32. Hilarys rule against imposing a prior sense is applied to two superficially parallel ablatives. A denial concerning begotten Wisdom does not by its grammar alone prohibit every reading of by the Spirit. SCTA pll1d32c6-d1e3539. -/
theorem two_grammatically_parallel_ablatives_do_not_by_that_fact_have_the_same_causal_force {Expression : Type}
    (wisdom love : Expression)
    (ablative constitutive admitted : Expression → Prop)
    (forms : ablative wisdom ∧ ablative love)
    (wisdomDenied : ¬ admitted wisdom)
    (qualifiedLove : admitted love)
    (causal : ∀ e, constitutive e → ¬ admitted e) :
    (ablative wisdom ∧ ablative love) ∧ ¬ constitutive love ∧ ¬ (∀ x y, ablative x → ablative y → (admitted x ↔ admitted y)) := by
  have notCausal := fun h => causal love h qualifiedLove
  exact ⟨forms, notCausal, fun uniform => wisdomDenied ((uniform wisdom love forms.1 forms.2).2 qualifiedLove)⟩

/-- I.32. Lombard openly distinguishes excluding the erroneous causal reading from settling the account of mutual love under all its aspects. SCTA pll1d32c6-d1e3558. -/
theorem excluding_exclusive_dependence_on_the_spirit_does_not_complete_every_part_of_the_explanation {Explanation : Type}
    (present fuller : Explanation)
    (ownsLove lovesThroughSpirit onlyThroughSpirit complete : Explanation → Prop)
    (intrinsic : ownsLove present)
    (witness : lovesThroughSpirit present)
    (exclusive : ∀ e, onlyThroughSpirit e → ¬ ownsLove e)
    (reserve : ¬ complete present)
    (criterion : ∀ e, complete e → lovesThroughSpirit e)
    (hypothesis : complete fuller) :
    (lovesThroughSpirit present ∧ ¬ onlyThroughSpirit present ∧ ¬ complete present) ∧ lovesThroughSpirit fuller ∧ ¬ (∀ e, lovesThroughSpirit e → ¬ onlyThroughSpirit e → complete e) := by
  have exclusion := qualified_love_through_the_spirit_excludes_the_exclusive_causal_reading (ownsLove present) (lovesThroughSpirit present) (onlyThroughSpirit present) intrinsic witness (exclusive present)
  exact ⟨⟨exclusion.1, exclusion.2, reserve⟩, criterion fuller hypothesis, fun all => reserve (all present exclusion.1 exclusion.2)⟩

/-- I.31. Under the preceding conclusion about shared nature, uncreated divinity rules out the creature-status attributed to the Son in the excerpt and to the Spirit likewise in Augustine’s full entry. SCTA pll1d31c4-d1e3572. -/
theorem the_one_uncreated_divine_nature_excludes_the_reported_creation_of_either_the_son_or_the_spirit {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (uncreated : Nature → Prop)
    (createdBy : Person → Person → Prop)
    (oneSon : nature son = nature father)
    (oneSpirit : nature spirit = nature father)
    (divinity : uncreated (nature father))
    (making : ∀ x y, createdBy x y → ¬ uncreated (nature y)) :
    (uncreated (nature son) ∧ uncreated (nature spirit)) ∧ ¬ (∃ p, createdBy p son) ∧ ¬ createdBy son spirit := by
  have unmadeSon : uncreated (nature son) := oneSon ▸ divinity
  have unmadeSpirit : uncreated (nature spirit) := oneSpirit ▸ divinity
  exact ⟨⟨unmadeSon,unmadeSpirit⟩,fun ⟨p,made⟩ => making p son made unmadeSon,fun made => making son spirit made unmadeSpirit⟩

/-- I.31. The same three-person profession blocks the personal identities reported under Noetus and Sabellius and the division of uncreated and created being reported under Arius, while preserving procession. SCTA pll1d31c4-d1e3572. -/
theorem the_personal_and_substantial_marks_reject_both_reports_without_erasing_the_origin_of_the_spirit {Person Nature : Type}
    (father son spirit : Person)
    (begets proceedsFrom : Person → Person → Prop)
    (nature : Person → Nature)
    (uncreated : Nature → Prop)
    (createdBy : Person → Person → Prop)
    (generation : begets father son)
    (irreflexive : ∀ p, ¬ begets p p)
    (naturalBirth : ∀ p q, begets p q → nature p = nature q)
    (procession : proceedsFrom spirit father)
    (noSelfOrigin : ∀ p, ¬ proceedsFrom p p)
    (notBegotten : ¬ begets father spirit)
    (naturalUnity : nature spirit = nature father)
    (divinity : uncreated (nature father))
    (making : ∀ x y, createdBy x y → ¬ uncreated (nature y)) :
    ((father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit) ∧ ¬ (∃ p, createdBy p son)) ∧ (proceedsFrom spirit father ∧ ¬ createdBy son spirit) := by
  have profession := the_three_personal_names_in_fulgentiuss_profession_designate_distinct_persons_of_the_one_nature father son spirit begets proceedsFrom nature generation irreflexive naturalBirth procession noSelfOrigin notBegotten naturalUnity
  have exclusions := the_one_uncreated_divine_nature_excludes_the_reported_creation_of_either_the_son_or_the_spirit father son spirit nature uncreated createdBy profession.2.1.1.symm naturalUnity divinity making
  exact ⟨⟨profession.1,exclusions.2.1⟩,procession,exclusions.2.2⟩

/-- I.31. Augustine distinguishes two names attached to one teaching from evidence that the teachings really differ. He reports uncertainty about explaining their classification under distinct entries in Epiphanius. SCTA pll1d31c4-d1e3572. -/
theorem new_names_for_an_already_identified_teaching_do_not_by_themselves_add_another_teaching {Label Content : Type}
    (noetians sabellians : Label)
    (teaching : Label → Content)
    (names : noetians ≠ sabellians)
    (continuity : teaching noetians = teaching sabellians) :
    (∃ x y, x ≠ y ∧ teaching x = teaching y) ∧ ¬ (∀ x y, teaching x = teaching y → x = y) := by
  exact ⟨⟨noetians,sabellians,names,continuity⟩,fun recover => names (recover noetians sabellians continuity)⟩

/-- I.31. Lombard offers a tentative explanation of assigning equality to the Son. Equality is common and reversible among all three; reception in the Son’s generation and the Spirit’s procession has an order. This does not make the Son the source from whom the Father received his perfection. SCTA pll1d31c5-d1e3504. -/
theorem the_three_equal_pairs_do_not_reverse_the_direction_of_the_origin_to_which_lombard_refers_the_appropriation {Person Nature : Type}
    (father son spirit : Person)
    (nature : Person → Nature)
    (equal comesFrom : Person → Person → Prop)
    (birth : nature father = nature son)
    (procession : nature spirit = nature son)
    (ground : ∀ x y, nature x = nature y → equal x y)
    (begotten : comesFrom son father)
    (fromFather : comesFrom spirit father)
    (fromSon : comesFrom spirit son)
    (unbegotten : ¬ comesFrom father son) :
    (equal father son ∧ equal son father) ∧ (equal spirit father ∧ equal father spirit ∧ equal spirit son ∧ equal son spirit) ∧ (comesFrom son father ∧ comesFrom spirit father ∧ comesFrom spirit son) ∧ ¬ (∀ x y, equal x y → comesFrom x y) := by
  have first := reciprocal_equality_has_one_essential_ground father son nature equal birth ground
  have second := reciprocal_equality_has_one_essential_ground spirit father nature equal (procession.trans birth.symm) ground
  have third := reciprocal_equality_has_one_essential_ground spirit son nature equal procession ground
  exact ⟨⟨first.2,first.1⟩,⟨second.2,second.1,third.2,third.1⟩,⟨begotten,fromFather,fromSon⟩,fun h => unbegotten (h father son first.2)⟩

/-- I.31. Augustine VI.5.7 distinguishes the Spirit as something common to Father and Son, or the coeternal consubstantial communion itself. Their union is essential. The faithful imitate it through grace and are united by a gift. Lombard’s abbreviated quotation gives the personal name and the following words of VII.3.6 extend the comparison to us. SCTA pll1d31c6-d1e3507. -/
theorem the_communion_of_father_and_son_and_the_union_received_by_the_faithful_have_different_grounds {Person Case : Type}
    (father son spirit : Person)
    (divine received : Case)
    (loveBy : Person → Person → Person)
    (isBond : Person → Person → Person → Prop)
    (united fromGift essential : Case → Prop)
    (outgoing : loveBy father son = spirit)
    (returning : loveBy son father = spirit)
    (concord : ∀ p x y, loveBy x y = p → loveBy y x = p → isBond p x y)
    (intrinsic : isBond spirit father son → essential divine)
    (withoutSuperior : ¬ fromGift divine)
    (grace : fromGift received)
    (giftUnites : ∀ x, fromGift x → united x)
    (essentialUnites : ∀ x, essential x → united x) :
    (isBond spirit father son ∧ essential divine ∧ united divine ∧ united received) ∧ (divine ≠ received ∧ ¬ (∀ x, united x → fromGift x)) := by
  have relation := the_same_personal_love_can_ground_the_concord_of_father_and_son father son spirit loveBy isBond outgoing returning concord
  have own := intrinsic relation.1
  have first := essentialUnites divine own
  exact ⟨⟨relation.1,own,first,giftUnites received grace⟩,⟨fun e => withoutSuperior (e.symm ▸ grace),fun h => withoutSuperior (h divine first)⟩⟩

/-- I.31. Augustine VII.3.6 offers alternative ways to name the Spirit and concludes he is wisdom under both because he is God and is spiritual immutable light. His two counterexamples to taking light without qualifications are the bodily sun and changeable spiritual creation. Lombard turns the first limb about charity into an affirmation. SCTA pll1d31c6-d1e3528. -/
theorem the_spirit_is_wisdom_under_either_proposed_way_of_naming_him_in_augustines_argument {Reading Being : Type}
    (charityName anotherName : Reading)
    (spirit sun createdSpirit : Being)
    (callsCharity : Reading → Prop)
    (god light immaterial immutable wise : Being → Prop)
    (first : callsCharity charityName)
    (alternative : ¬ callsCharity anotherName)
    (deity : god spirit)
    (divineLight : ∀ x, god x → light x ∧ immaterial x ∧ immutable x)
    (wisdom : ∀ x, wise x ↔ light x ∧ immaterial x ∧ immutable x)
    (visible : light sun)
    (bodily : ¬ immaterial sun)
    (created : light createdSpirit ∧ immaterial createdSpirit)
    (changes : ¬ immutable createdSpirit) :
    (wise spirit ∧ (callsCharity charityName ∧ wise spirit) ∧ (¬ callsCharity anotherName ∧ wise spirit)) ∧ (¬ wise sun ∧ ¬ wise createdSpirit) ∧ ¬ (∀ x, light x → wise x) ∧ ¬ (∀ x, light x ∧ immaterial x → wise x) := by
  have spiritWise := (wisdom spirit).2 (divineLight spirit deity)
  have notSun : ¬ wise sun := fun h => bodily ((wisdom sun).1 h).2.1
  have notCreated : ¬ wise createdSpirit := fun h => changes ((wisdom createdSpirit).1 h).2.2
  exact ⟨⟨spiritWise,⟨first,spiritWise⟩,⟨alternative,spiritWise⟩⟩,⟨notSun,notCreated⟩,fun all => notSun (all sun visible),fun all => notCreated (all createdSpirit created)⟩

/-- I.32. Augustine VI.5.7 alludes to Ephesians 4:3 and then expressly contrasts the bond of Father and Son with the unity Christians imitate through grace. Lombard uses the first instance to secure their own gift and intrinsic unity. SCTA pll1d32c1-d1e3533. -/
theorem imitating_the_divine_unity_of_peace_by_grace_does_not_give_the_imitators_the_same_manner_of_possessing_it {Community : Type}
    (divine community : Community)
    (keepsPeace imitatesByGrace fromAnother : Community → Prop)
    (divinePeace : keepsPeace divine)
    (own : ¬ fromAnother divine)
    (imitation : imitatesByGrace community)
    (rule : ∀ p, imitatesByGrace p → keepsPeace p ∧ fromAnother p) :
    (keepsPeace divine ∧ keepsPeace community ∧ divine ≠ community) ∧ ¬ (∀ p, keepsPeace p → fromAnother p) ∧ ¬ (∀ p, keepsPeace p → ¬ fromAnother p) := by
  have human := rule community imitation
  exact ⟨⟨divinePeace,human.1,(fun same => own (same ▸ human.2))⟩,(fun all => own (all divine divinePeace)),fun all => all community human.1 human.2⟩

/-- I.32. Augustine XV.7.12 asks about the three operations of each person and the three persons as objects. Lombard selects the Father’s loving. His inference separates a denial of exclusive mediation from a denial of any reciprocal love by the Spirit. SCTA pll1d32c1-d1e3557. -/
theorem the_fathers_own_love_of_the_son_and_their_love_through_the_gift_answer_two_different_negations {Person : Type}
    (father son : Person)
    (wisdom ownLove : Person → Prop)
    (throughGift loves : Person → Person → Prop)
    (onlyByGift : Person → Prop)
    (wise : wisdom father)
    (withoutLove : ∀ p, ¬ ownLove p → ¬ wisdom p)
    (sole : ∀ p, onlyByGift p → ¬ ownLove p)
    (directions : throughGift father son ∧ throughGift son father)
    (pos : ∀ x y, throughGift x y → loves x y) :
    (ownLove father ∧ ¬ onlyByGift father) ∧ (loves father son ∧ loves son father) ∧ ¬ (∀ x y, ¬ throughGift x y) ∧ ¬ (∀ x y, throughGift x y → onlyByGift x) := by
  have intrinsic : ownLove father := by
    apply Classical.byContradiction
    exact fun no => withoutLove father no wise
  have noSole := fun h => sole father h intrinsic
  exact ⟨⟨intrinsic,noSole⟩,⟨pos father son directions.1,pos son father directions.2⟩,(fun none => none father son directions.1),fun only => noSole (only father son directions.1)⟩

/-- I.32. Augustine’s earlier question 23 argues by two modes, generation and mutable participation. The ascription of wisdom to the Father is compatible with his giving origin to the Son, whereas the participation case admits loss. SCTA pl-l1d32c2-d1e3542. -/
theorem the_two_modes_of_wisdom_in_the_earlier_question_assign_the_origin_to_the_father_and_exclude_participation {Subject : Type}
    (father mind : Subject)
    (wise capableOfLoss byParticipation originatesWisdom : Subject → Prop)
    (wisdom : wise father)
    (options : ∀ x, wise x → originatesWisdom x ∨ byParticipation x)
    (participation : ∀ x, byParticipation x → capableOfLoss x)
    (unfailing : ¬ capableOfLoss father)
    (soul : byParticipation mind) :
    (originatesWisdom father ∧ ¬ byParticipation father) ∧ (capableOfLoss mind ∧ father ≠ mind) ∧ ¬ (∀ x, wise x → byParticipation x) := by
  have fixed := fun h => unfailing (participation father h)
  have source := (options father wisdom).resolve_right fixed
  have change := participation mind soul
  exact ⟨⟨source,fixed⟩,⟨change,(fun same => unfailing (same ▸ change))⟩,fun all => fixed (all father wisdom)⟩

/-- I.32. In XV.7.12 an exclusive assignment of understanding to the Son makes the Son wise for the Father. Under divine simplicity the dependency would extend to the Father’s being. Lombard quotes this argument after treating the distinction of personal origins and common wisdom. SCTA pl-l1d32c2-d1e3596. -/
theorem assigning_all_understanding_to_the_son_would_make_him_the_cause_of_the_fathers_wisdom_and_being
    (soleIntellect borrowedWisdom borrowedBeing generatedBySon madeBySon : Prop)
    (division : soleIntellect → borrowedWisdom)
    (simplicity : borrowedWisdom → borrowedBeing)
    (modes : borrowedBeing → generatedBySon ∨ madeBySon)
    (unbegotten : ¬ generatedBySon)
    (unmade : ¬ madeBySon) :
    ¬ soleIntellect ∧ ¬ borrowedWisdom ∧ ¬ borrowedBeing := by
  have exclusion := wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode borrowedWisdom borrowedBeing generatedBySon madeBySon simplicity modes unbegotten unmade
  exact ⟨(fun h => exclusion.2 (division h)),exclusion.2,exclusion.1⟩

/-- I.32. Lombard’s first objection separates a wisdom by which the Father is wise from one by which he is not. Its second uses begotten and unbegotten. Both distinguish personal referents. Lombard’s different reasons for the paternal genitive leave one essential wisdom for both. SCTA pll1d32c4-d1e3507. -/
theorem the_two_subjects_called_the_fathers_wisdom_do_not_supply_two_divine_wisdoms_by_either_count {Person Wisdom : Type}
    (father son : Person)
    (isBorn isGroundOfFathersWisdom calledFathersWisdom : Person → Prop)
    (essentialWisdom : Person → Wisdom)
    (first : ¬ isBorn father ∧ isBorn son)
    (second : isGroundOfFathersWisdom father ∧ ¬ isGroundOfFathersWisdom son)
    (name : calledFathersWisdom father ∧ calledFathersWisdom son)
    (one : essentialWisdom father = essentialWisdom son) :
    (father ≠ son ∧ calledFathersWisdom father ∧ calledFathersWisdom son) ∧ ¬ (∀ p q, ¬ isBorn p → isBorn q → essentialWisdom p ≠ essentialWisdom q) ∧ ¬ (∀ p q, isGroundOfFathersWisdom p → ¬ isGroundOfFathersWisdom q → essentialWisdom p ≠ essentialWisdom q) ∧ ¬ (∀ p q, calledFathersWisdom p → calledFathersWisdom q → p = q) := by
  have distinct : father ≠ son := fun same => first.1 (same ▸ first.2)
  exact ⟨⟨distinct,name.1,name.2⟩,(fun count => count father son first.1 first.2 one),(fun count => count father son second.1 second.2 one),fun identify => distinct (identify father son name.1 name.2)⟩

/-- I.31. Two subjects in a comparison of likeness. SCTA pll1d31c1-d1e3504. -/
theorem a_comparison_of_distinct_subjects_can_be_reciprocal_without_making_the_son_the_father_or_either_his_own_image {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (imageOf compared : Person → Person → Prop)
    (portrait : imageOf son father)
    (other : ∀ x, ¬ imageOf x x)
    (full : ∀ x y, imageOf x y → nature x = nature y)
    (usage : ∀ x y, compared x y ↔ x ≠ y ∧ nature x = nature y) :
    (compared son father ∧ compared father son) ∧ (¬ compared son son ∧ nature son = nature son) ∧ ¬ imageOf father father := by
  have prior := being_someones_image_presupposes_a_distinction_from_the_original_it_manifests son father imageOf nature portrait other full
  exact ⟨⟨(usage son father).2 prior,(usage father son).2 ⟨Ne.symm prior.1,prior.2.symm⟩⟩,⟨fun h => ((usage son son).1 h).1 rfl,rfl⟩,other father⟩

/-- I.31. Why sonship cannot supply the ground of equality. SCTA pll1d31c1-d1e3525. -/
theorem the_mutual_predication_of_equality_cannot_be_grounded_in_each_person_having_the_sons_relative_title {Person : Type}
    (father son : Person)
    (sonTitle : Person → Prop)
    (relativeGround absoluteGround essentialGround : Prop)
    (names : sonTitle son ∧ ¬ sonTitle father)
    (alternatives : relativeGround ∨ absoluteGround)
    (commonCriterion : relativeGround → (sonTitle son ↔ sonTitle father))
    (substance : absoluteGround → essentialGround) :
    ¬ relativeGround ∧ absoluteGround ∧ essentialGround := by
  have exclude : ¬ relativeGround := fun h => names.2 ((commonCriterion h).1 names.1)
  have absolute : absoluteGround := alternatives.resolve_left exclude
  exact ⟨exclude,absolute,substance absolute⟩

/-- I.31. From one essential perfection to all. SCTA pll1d31c1-d1e3543. -/
theorem under_the_simplicity_premise_equality_in_one_essential_perfection_rules_out_an_inequality_in_any_other {Person Perfection : Type}
    (father son : Person)
    (givenMark : Perfection)
    (essential : Perfection → Prop)
    (degree : Person → Perfection → Nat)
    (fullness : Person → Nat)
    (mark : essential givenMark)
    (equality : degree son givenMark = degree father givenMark)
    (simplicity : ∀ p k, essential k → degree p k = fullness p) :
    fullness son = fullness father ∧ (∀ k, essential k → degree son k = degree father k) ∧ ¬ (∃ k, essential k ∧ degree son k ≠ degree father k) := by
  have same := (simplicity son givenMark mark).symm.trans (equality.trans (simplicity father givenMark mark))
  have each : ∀ k, essential k → degree son k = degree father k := fun k m => (simplicity son k m).trans (same.trans (simplicity father k m).symm)
  exact ⟨same,each,fun ⟨k,m,h⟩ => h (each k m)⟩

/-- I.31. The further comparison of love with wisdom. SCTA pll1d31c1-d1e3543. -/
theorem in_augustines_argument_the_full_love_of_wisdom_cannot_fall_short_of_the_wisdom_loved
    (love wisdom paternal : Nat)
    (noShortfall : wisdom ≤ love)
    (unsurpassed : love ≤ wisdom)
    (sonEqualsFather : wisdom = paternal) :
    love = wisdom ∧ love = paternal ∧ ¬ (love < wisdom) := by
  have same := the_two_exclusions_recover_equality_of_measure love wisdom noShortfall unsurpassed
  exact ⟨same,same.trans sonEqualsFather,by omega⟩

/-- I.31. Knowing successive works in an abiding Word. SCTA pll1d31c2-d1e3523. -/
theorem the_temporal_succession_of_the_effects_of_the_word_cannot_by_itself_imply_a_succession_in_divine_knowledge {Work Art Time : Type}
    (older newer : Work)
    (word : Art)
    (early late : Time)
    (madeThrough knownIn : Work → Art → Prop)
    (exemplar : Work → Art)
    (existsAt knownAt : Work → Time → Prop)
    (distinct : older ≠ newer)
    (works : madeThrough older word ∧ madeThrough newer word)
    (reason : ∀ x, madeThrough x word → exemplar x = word)
    (knowledge : ∀ x, madeThrough x word → knownIn x (exemplar x))
    (abiding : ∀ x t, knownIn x word → knownAt x t)
    (succession : existsAt older early ∧ ¬ existsAt newer early ∧ existsAt newer late) :
    (knownAt older early ∧ knownAt newer early ∧ knownAt newer late) ∧ (∃ x, ¬ existsAt x early ∧ existsAt x late ∧ knownAt x early) ∧ ¬ (∀ x, ¬ existsAt x early → existsAt x late → ¬ knownAt x early) := by
  have prior := the_unvarying_exemplars_in_the_one_living_word_do_not_multiply_the_divine_art_by_the_number_of_works older newer word madeThrough knownIn exemplar distinct works reason knowledge
  have before := abiding newer early prior.1.2.2
  exact ⟨⟨abiding older early prior.1.2.1,before,abiding newer late prior.1.2.2⟩,⟨newer,succession.2.1,succession.2.2,before⟩,fun transfer => transfer newer succession.2.1 succession.2.2 before⟩

/-- I.31. Personal distinction without three shares in the divine fullness. SCTA pll1d31c2-d1e3539. -/
theorem the_mutual_determination_of_the_three_personal_terms_does_not_require_a_partitive_sum_of_three_divine_perfections {Person Perfection : Type}
    (father son spirit : Person)
    (full : Perfection → Prop)
    (has : Person → Perfection → Prop)
    (distinct : father ≠ son)
    (possession : ∀ k, (has father k ↔ full k) ∧ (has son k ↔ full k) ∧ (has spirit k ↔ full k)) :
    father ≠ son ∧ (∀ k, (has father k ∨ has son k ∨ has spirit k) ↔ (has father k ∧ has son k ∧ has spirit k)) ∧ ¬ (∃ k, has father k ∧ ¬ has spirit k) := by
  refine ⟨distinct,?_,?_⟩
  · intro k
    obtain ⟨a,b,c⟩ := possession k
    exact ⟨fun h => by
      have w := h.elim a.1 (fun h => h.elim b.1 c.1)
      exact ⟨a.2 w,b.2 w,c.2 w⟩,fun h => Or.inl h.1⟩
  · rintro ⟨k,p,n⟩
    exact n ((possession k).2.2.2 ((possession k).1.1 p))

/-- I.31. What follows from an explanation a reader only partly understands. SCTA pll1d31c2-d1e3563. -/
theorem a_real_but_partial_understanding_can_call_for_thanksgiving_without_giving_the_reader_exhaustive_knowledge {Reader Claim : Type}
    (reader : Reader)
    (seen openClaim : Claim)
    (understands studies : Reader → Claim → Prop)
    (grateful : Reader → Prop)
    (limited : understands reader seen ∧ ¬ understands reader openClaim)
    (gratitude : ∀ r k, understands r k → grateful r)
    (inquiry : ∀ r k, ¬ understands r k → studies r k) :
    (grateful reader ∧ studies reader openClaim) ∧ ¬ (∀ r, (∃ k, understands r k) → (∀ k, understands r k)) := by
  exact ⟨⟨gratitude reader seen limited.1,inquiry reader openClaim limited.2⟩,fun complete => limited.2 (complete reader ⟨seen,limited.1⟩ openClaim)⟩

/-- I.31. To whom is the temple dedicated?. SCTA pll1d31c6-d1e3528. -/
theorem the_inhabitation_and_dedication_of_the_christians_body_ground_augustines_exclusion_of_a_merely_ministerial_spirit {Person Temple : Type}
    (spirit servant : Person)
    (body : Temple)
    (dwells dedicatedTo : Person → Temple → Prop)
    (divine : Person → Prop)
    (paul : dwells spirit body ∧ dedicatedTo spirit body)
    (temple : ∀ p, dedicatedTo p body → divine p)
    (minister : dwells servant body ∧ ¬ divine servant) :
    (divine spirit ∧ ¬ dedicatedTo servant body) ∧ spirit ≠ servant ∧ ¬ (∀ p, dwells p body → divine p) := by
  have deity := temple spirit paul.2
  exact ⟨⟨deity,fun h => minister.2 (temple servant h)⟩,fun same => minister.2 (same ▸ deity),fun all => minister.2 (all servant minister.1)⟩

/-- I.32. Why memory, understanding and love cannot be partitioned among the three. SCTA pll1d32c1-d1e3557. -/
theorem augustines_own_understanding_and_love_exclude_assigning_each_of_the_three_persons_only_one_of_memory_understanding_and_love {Person : Type}
    (father son : Person)
    (wise knows loves remembers : Person → Prop)
    (patWisdom : wise father)
    (sonWisdom : wise son)
    (wisdomActs : ∀ p, wise p → knows p ∧ loves p ∧ remembers p)
    (different : father ≠ son) :
    (knows father ∧ loves father ∧ remembers son) ∧ ¬ (∀ p, knows p → p = son) ∧ ¬ (∀ p, remembers p → p = father) := by
  have pat := wisdomActs father patWisdom
  have mem := (wisdomActs son sonWisdom).2.2
  exact ⟨⟨pat.1,pat.2.1,mem⟩,fun monopoly => different (monopoly father pat.1),fun monopoly => different (monopoly son mem).symm⟩

/-- I.32. The force of Augustine’s reconsideration. SCTA pl-l1d32c2-d1e3563. -/
theorem the_early_rejection_of_participated_wisdom_and_the_later_rejection_of_a_begotten_cause_of_the_fathers_wisdom_can_both_be_retained {Subject : Type}
    (father mind : Subject)
    (wise capableOfLoss participates begetsWisdom : Subject → Prop)
    (dependsWisdom dependsBeing generated made : Prop)
    (wisdomFather : wise father)
    (options : ∀ p, wise p → begetsWisdom p ∨ participates p)
    (canLose : ∀ p, participates p → capableOfLoss p)
    (unfailing : ¬ capableOfLoss father)
    (soul : participates mind)
    (simplicity : dependsWisdom → dependsBeing)
    (modes : dependsBeing → generated ∨ made)
    (noBirth : ¬ generated)
    (noMaking : ¬ made) :
    (begetsWisdom father ∧ ¬ participates father) ∧ (capableOfLoss mind ∧ father ≠ mind) ∧ (¬ dependsWisdom ∧ ¬ dependsBeing) := by
  have early := the_two_modes_of_wisdom_in_the_earlier_question_assign_the_origin_to_the_father_and_exclude_participation father mind wise capableOfLoss participates begetsWisdom wisdomFather options canLose unfailing soul
  have late := wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode dependsWisdom dependsBeing generated made simplicity modes noBirth noMaking
  exact ⟨early.1,early.2.1,late.2,late.1⟩

/-- I.32. Acting through oneself and acting from oneself. SCTA pll1d32c3-d1e3507. -/
theorem the_two_readings_of_through_himself_agree_on_the_sons_own_activity_and_his_receiving_the_power_to_act {Person Sense : Type}
    (son : Person)
    (own independent : Sense)
    (means : Sense → Person → Prop)
    (actsByOwn fromAnother underived : Person → Prop)
    (intrinsic : actsByOwn son)
    (origin : fromAnother son)
    (excl : ∀ p, underived p → ¬ fromAnother p)
    (ownUse : ∀ p, means own p ↔ actsByOwn p)
    (sourceUse : ∀ p, means independent p ↔ underived p) :
    (means own son ∧ ¬ means independent son) ∧ own ≠ independent ∧ ¬ (∀ p, actsByOwn p → underived p) := by
  have prior := wise_through_oneself_need_not_mean_having_wisdom_from_oneself son actsByOwn fromAnother underived intrinsic origin excl
  have yes := (ownUse son).2 intrinsic
  have no : ¬ means independent son := fun h => excl son ((sourceUse son).1 h) origin
  exact ⟨⟨yes,no⟩,fun same => no (same ▸ yes),prior⟩

/-- I.32. Two textual readings of the Son’s own act. SCTA pll1d32c3-d1e3507. -/
theorem the_mutual_indwelling_in_hilarys_johannine_argument_does_not_reverse_the_direction_in_which_the_son_receives_his_power {Person Work : Type}
    (father son : Person)
    (act : Work)
    (indwells sourceOfPower : Person → Person → Prop)
    (does pleases : Person → Work → Prop)
    (indwelling : indwells father son ∧ indwells son father)
    (origin : sourceOfPower father son ∧ ¬ sourceOfPower son father)
    (pleasing : pleases son act)
    (effective : ∀ p x, pleases p x → does p x) :
    (does son act ∧ sourceOfPower father son) ∧ ¬ (∀ p q, indwells p q → sourceOfPower p q) ∧ ¬ (∀ p x, does p x → (∀ q, ¬ sourceOfPower q p)) := by
  have work := effective son act pleasing
  exact ⟨⟨work,origin.1⟩,fun reverse => origin.2 (reverse son father indwelling.2),fun alone => alone son act work father origin.1⟩

/-- I.32. The genitive in the two arguments for two wisdoms. SCTA pll1d32c4-d1e3504. -/
theorem the_word_whose_birth_distinguishes_him_from_the_father_does_not_constitute_a_second_wisdom_by_being_called_wisdom {Person Wisdom : Type}
    (father son : Person)
    (born grounds named : Person → Prop)
    (essentialWisdom : Person → Wisdom)
    (origin : ¬ born father ∧ born son)
    (difference : grounds father ∧ ¬ grounds son)
    (doubleName : named father ∧ named son)
    (one : essentialWisdom father = essentialWisdom son) :
    (∃ p q, named p ∧ named q ∧ p ≠ q ∧ essentialWisdom p = essentialWisdom q) ∧ ¬ (∀ p q, grounds p → ¬ grounds q → essentialWisdom p ≠ essentialWisdom q) ∧ ¬ (∀ p q, ¬ born p → born q → essentialWisdom p ≠ essentialWisdom q) := by
  have prior := the_two_subjects_called_the_fathers_wisdom_do_not_supply_two_divine_wisdoms_by_either_count father son born grounds named essentialWisdom origin difference doubleName one
  exact ⟨⟨father,son,doubleName.1,doubleName.2,prior.1.1,one⟩,prior.2.2.1,prior.2.1⟩

/-- I.32. Predicating the divine essence of one person and of the three. SCTA pll1d32c5-d1e3501. -/
theorem sharing_the_one_essential_love_and_wisdom_does_not_make_the_son_or_the_spirit_the_entire_trinity {Person Essence : Type}
    (father son spirit : Person)
    (wisdom love : Person → Essence)
    (born proceeds : Person → Prop)
    (oneWisdom : wisdom father = wisdom son ∧ wisdom son = wisdom spirit)
    (oneLove : ∀ p, love p = wisdom p)
    (generation : ¬ born father ∧ born son)
    (procession : ¬ proceeds father ∧ proceeds spirit) :
    (love spirit = love father ∧ wisdom son = wisdom father) ∧ ¬ (∀ p, love p = love spirit → p = spirit) ∧ ¬ (∀ p, wisdom p = wisdom son → p = son) := by
  have equalLove := (oneLove spirit).trans ((oneWisdom.1.trans oneWisdom.2).symm.trans (oneLove father).symm)
  have notSpirit : father ≠ spirit := fun same => procession.1 (same.symm ▸ procession.2)
  have notSon : father ≠ son := fun same => generation.1 (same.symm ▸ generation.2)
  exact ⟨⟨equalLove,oneWisdom.1.symm⟩,fun all => notSpirit (all father equalLove.symm),fun all => notSon (all father oneWisdom.1)⟩

/-- I.32. What the parallel ablatives settle. SCTA pll1d32c6-d1e3539. -/
theorem the_two_relational_uses_remain_distinct_when_the_reader_has_excluded_a_cause_of_being_without_resolving_the_mode_of_love {Expression : Type}
    (wisdom love : Expression)
    (ablative constitutive admitted explained : Expression → Prop)
    (forms : ablative wisdom ∧ ablative love)
    (denied : ¬ admitted wisdom)
    (affirmed : admitted love)
    (causal : ∀ e, constitutive e → ¬ admitted e)
    (reservation : ¬ explained love) :
    (¬ constitutive love ∧ admitted love ∧ ¬ explained love) ∧ ¬ (∀ x y, ablative x → ablative y → (admitted x ↔ admitted y)) ∧ ¬ (∀ x, admitted x → explained x) := by
  have prior := two_grammatically_parallel_ablatives_do_not_by_that_fact_have_the_same_causal_force wisdom love ablative constitutive admitted forms denied affirmed causal
  exact ⟨⟨prior.2.1,affirmed,reservation⟩,prior.2.2,fun all => reservation (all love affirmed)⟩

end Lombard
