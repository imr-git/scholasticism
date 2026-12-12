import Scholasticism.Lombard.SanctificationAndDivineAgencyArguments
namespace Lombard

/-- III.5.1 explicitly recalls I.5.1. Sharing the divine nature blocks a literal generation of nature by nature. SCTA pl-l3d5c1-d1e188, pl-l3d5c1-d1e206. -/
theorem the_common_essence_is_not_begotten_even_though_its_possessor_is_begotten {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (begotten : Person → Prop)
    (generates : Nature → Nature → Prop)
    (personal : begotten son)
    (one : nature father = nature son)
    (noSelf : ∀ n, ¬ generates n n) :
    begotten son ∧ ¬ generates (nature father) (nature son) := by
  exact ⟨personal, substituting_the_same_reality_for_its_begetter_would_give_self_generation (nature father) (nature son) generates one noSelf⟩

/-- III.5.1. Personal restriction of incarnation and the shared nature in the Son. SCTA pl-l3d5c1-d1e166, pl-l3d5c1-d1e170, pl-l3d5c1-d1e179, pl-l3d5c1-d1e185, pl-l3d5c1-d1e188, pl-l3d5c1-d1e212, pl-l3d5c1-d1e216, pl-l3d5c1-d1e231, pl-l3d5c1-d1e243, pl-l3d5c1-d1e255, pl-l3d5c1-d1e258, pl-l3d5c1-d1e270, pl-l3d5c1-d1e280, pl-l3d5c1-d1e289, pl-l3d5c1-d1e295, pl-l3d5c1-d1e304, pl-l3d5c1-d1e316. -/
theorem the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis {Person Nature : Type}
    (father son : Person)
    (deity : Nature)
    (hasNature unitedHere : Person → Nature → Prop)
    (shared : ∀ p, hasNature p deity)
    (inWord : unitedHere son deity)
    (proper : ∀ p, unitedHere p deity → p = son)
    (persons : father ≠ son) :
    (∃ p, hasNature p deity ∧ unitedHere p deity) ∧ ¬ (∀ p, hasNature p deity → unitedHere p deity) := by
  exact ⟨⟨son, shared son, inWord⟩, fun distribute => persons (proper father (distribute father (shared father)))⟩

/-- III.5.2. The persistence of two distinct natures in union rules out nature-to-nature identity as a necessary condition. SCTA pl-l3d5c2-d1e117, pl-l3d5c2-d1e126, pl-l3d5c2-d1e129, pl-l3d5c2-d1e133, pl-l3d5c2-d1e136. -/
theorem union_of_natures_in_one_person_does_not_require_conversion_of_either_nature {Nature Person : Type}
    (divine human : Nature)
    (word : Person)
    (united : Person → Nature → Nature → Prop)
    (union : united word divine human)
    (distinct : divine ≠ human) :
    united word divine human ∧ ¬ (∀ p x y, united p x y → x = y) := by
  exact ⟨union, fun collapse => distinct (collapse word divine human union)⟩

/-- III.5.3. The Boethian objection requires independent subsistence in this case. SCTA pl-l3d5c3-d1e112, pl-l3d5c3-d1e115, pl-l3d5c3-d1e118, pl-l3d5c3-d1e124, pl-l3d5c3-d1e128, pl-l3d5c3-d1e158, pl-l3d5c3-d1e161, pl-l3d5c3-d1e165. -/
theorem a_rational_soul_always_united_to_another_does_not_supply_an_antecedent_human_person {Time : Type}
    (soulExists united independentlySubsists alreadyPerson : Time → Prop)
    (always : ∀ t, soulExists t → united t)
    (criterion : ∀ t, alreadyPerson t → independentlySubsists t)
    (incompatible : ∀ t, united t → ¬ independentlySubsists t) :
    ¬ (∃ t, soulExists t ∧ alreadyPerson t) := by
  rintro ⟨t, existsAt, personal⟩
  exact incompatible t (always t existsAt) (criterion t personal)

/-- III.5. The argument from Augustine and Hilary substitutes the divine and human natures for the forms in the received statement. SCTA pl-l3d5c1-d1e216, pl-l3d5c1-d1e231, pl-l3d5c1-d1e243, pl-l3d5c1-d1e255. -/
theorem substitution_of_the_two_senses_of_form_yields_nature_assuming_nature {Reality : Type}
    (formOfGod formOfServant divineNature humanNature : Reality)
    (takes : Reality → Reality → Prop)
    (authority : takes formOfGod formOfServant)
    (divine : formOfGod = divineNature)
    (human : formOfServant = humanNature) :
    takes divineNature humanNature := by
  rw [← divine, ← human]
  exact authority

/-- III.5. The Word is personally the bearer of the assumed humanity. The expression a man was assumed concerns his nature. SCTA pl-l3d5c3-d1e128, pl-l3d5c3-d1e131, pl-l3d5c3-d1e143, pl-l3d5c3-d1e152, pl-l3d5c3-d1e158, pl-l3d5c3-d1e161, pl-l3d5c3-d1e165. -/
theorem concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person {Nature Person : Type}
    (human : Nature)
    (word : Person)
    (borneBy : Nature → Person → Prop)
    (assumed : Nature → Prop)
    (humanity : assumed human)
    (incarnation : borneBy human word)
    (personalUnity : ∀ p, borneBy human p → p = word) :
    (∃ n, assumed n ∧ borneBy n word) ∧ ¬ (∃ p, p ≠ word ∧ borneBy human p) := by
  constructor
  · exact ⟨human, humanity, incarnation⟩
  · rintro ⟨p, ne, bears⟩
    exact ne (personalUnity p bears)

/-- III.5. Fulgentius distinguishes receiving a nature into the divine person from receiving an already subsisting human person. His account specifies the flesh and rational soul as assumed for their healing. SCTA pl-l3d5c1-d1e123, pl-l3d5c1-d1e130, pl-l3d5c1-d1e151, pl-l3d5c1-d1e157, pl-l3d5c1-d1e163. -/
theorem the_contents_of_the_healing_assumption_do_not_add_an_independently_subsisting_human_person {Nature Person Part : Type}
    (human : Nature)
    (word : Person)
    (flesh soul : Part)
    (borneBy : Nature → Person → Prop)
    (assumed : Nature → Prop)
    (included : Part → Nature → Prop)
    (toHeal : Part → Prop)
    (humanity : assumed human)
    (incarnation : borneBy human word)
    (personalUnity : ∀ p, borneBy human p → p = word)
    (parts : included flesh human ∧ included soul human)
    (purpose : toHeal flesh ∧ toHeal soul) :
    (∃ n, assumed n ∧ borneBy n word ∧ included flesh n ∧ included soul n) ∧ (toHeal flesh ∧ toHeal soul) ∧ ¬ (∃ p, p ≠ word ∧ borneBy human p) := by
  have one := concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person human word borneBy assumed humanity incarnation personalUnity
  exact ⟨⟨human, humanity, incarnation, parts⟩, purpose, one.2⟩

/-- III.5. Lombard distinguishes exclusivity of the personal assumption, the joint making of the servant form, and the qualified natural predication. A distributive interpretation of the latter would contradict Toledo. SCTA pl-l3d5c1-d1e170, pl-l3d5c1-d1e179, pl-l3d5c1-d1e185, pl-l3d5c1-d1e270, pl-l3d5c1-d1e280, pl-l3d5c1-d1e289. -/
theorem the_councils_exclusion_of_a_common_personal_assumption_allows_the_nature_to_be_united_in_one_person {Person Nature : Type}
    (father son spirit : Person)
    (deity : Nature)
    (hasNature unitedHere : Person → Nature → Prop)
    (works : Person → Prop)
    (common : ∀ p, hasNature p deity)
    (one : unitedHere son deity)
    (exclusive : ∀ p, unitedHere p deity → p = son)
    (distinct : father ≠ son)
    (alsoDistinct : spirit ≠ son)
    (acts : works father ∧ works son ∧ works spirit) :
    ((∀ p, hasNature p deity → unitedHere p deity) → unitedHere father deity ∧ unitedHere spirit deity) ∧ (∃ p, hasNature p deity ∧ unitedHere p deity) ∧ (works father ∧ ¬ unitedHere father deity) ∧ (works spirit ∧ ¬ unitedHere spirit deity) ∧ works son := by
  have account := the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis father son deity hasNature unitedHere common one exclusive distinct
  exact ⟨fun allPersons => ⟨allPersons father (common father), allPersons spirit (common spirit)⟩, account.1, ⟨acts.1, fun h => distinct (exclusive father h)⟩, ⟨acts.2.2, fun h => alsoDistinct (exclusive spirit h)⟩, acts.2.1⟩

/-- III.5. Lombard explicitly gives a separated soul existing in its own right the name person. He withholds it from the particular soul always personally joined to another. The standing condition of his reply differs from the continuing aptitude for union in Aquinas. SCTA pl-l3d5c3-d1e118, pl-l3d5c3-d1e124. -/
theorem the_separated_soul_existing_on_its_own_and_christs_soul_personally_united_to_the_word_have_different_verdicts_in_lombards_account {Subject : Type}
    (apartSoul christsSoul : Subject)
    (rational standingAlone personallyJoined calledPerson : Subject → Prop)
    (souls : rational apartSoul ∧ rational christsSoul)
    (apart : standingAlone apartSoul)
    (joined : personallyJoined christsSoul)
    (exclusive : ∀ x, personallyJoined x → ¬ standingAlone x)
    (criterion : ∀ x, rational x → (calledPerson x ↔ standingAlone x)) :
    (calledPerson apartSoul ∧ ¬ calledPerson christsSoul) ∧ ¬ (∀ x, rational x → calledPerson x) ∧ ¬ (∀ x, rational x → ¬ calledPerson x) := by
  have separated := (criterion apartSoul souls.1).2 apart
  have dependent : ¬ calledPerson christsSoul := fun p => exclusive christsSoul joined ((criterion christsSoul souls.2).1 p)
  exact ⟨⟨separated, dependent⟩, fun all => dependent (all christsSoul souls.2), fun none => none apartSoul souls.1 separated⟩

/-- III.5. The anathema printed as Augustine is also transmitted as the Toledan profession anathematism 5. The two forms deny refusal of the man assumed, or flesh assumed without soul. A fully assumed humanity with one personal bearer satisfies both tests. SCTA pl-l3d5c3-d1e131, pl-l3d5c3-d1e158, pl-l3d5c3-d1e161. -/
theorem the_toledan_confession_of_the_man_assumed_and_its_exclusion_of_flesh_without_soul_allow_one_personal_bearer {Nature Person Part : Type}
    (human : Nature)
    (word : Person)
    (flesh soul : Part)
    (borneBy : Nature → Person → Prop)
    (assumed : Nature → Prop)
    (includesPart : Part → Nature → Prop)
    (uptake : assumed human)
    (unity : borneBy human word)
    (unique : ∀ p, borneBy human p → p = word)
    (parts : includesPart flesh human ∧ includesPart soul human) :
    (∃ n, assumed n ∧ borneBy n word ∧ includesPart flesh n ∧ includesPart soul n) ∧ ¬ (assumed human ∧ includesPart flesh human ∧ ¬ includesPart soul human) ∧ ¬ (∃ p, p ≠ word ∧ borneBy human p) := by
  have humanCase := concrete_reference_to_the_assumed_humanity_does_not_supply_a_second_person human word borneBy assumed uptake unity unique
  exact ⟨⟨human, uptake, unity, parts⟩, fun alone => alone.2.2 parts.2, humanCase.2⟩

/-- III.5. The proof from a singular recipient in Psalm 64.5 is tested against Augustines alternative corporate interpretation and Lombards own explicit nature/person distinction in his Psalter gloss. SCTA pl-l3d5c3-d1e152, pl-l3d5c3-d1e158. -/
theorem the_singular_of_the_psalm_allows_both_the_humanity_assumed_and_the_one_body_of_many_members_in_augustines_two_readings {Member Body : Type}
    (first second : Member)
    (body : Body)
    (belongsTo : Member → Body → Prop)
    (chosenBody : Body → Prop)
    (members : belongsTo first body ∧ belongsTo second body)
    (different : first ≠ second)
    (elected : chosenBody body)
    (oneBody : ∀ b, chosenBody b → b = body) :
    (∃ b, chosenBody b ∧ (∀ other, chosenBody other → other = b)) ∧ (∃ x y, belongsTo x body ∧ belongsTo y body ∧ x ≠ y) ∧ ¬ (∀ b x y, chosenBody b → belongsTo x b → belongsTo y b → x = y) := by
  exact ⟨⟨body, elected, oneBody⟩, ⟨first, second, members.1, members.2, different⟩, fun all => different (all body first second elected members.1 members.2)⟩

/-- III.5. In Lombards counterfactual the abstract wording would be read soundly if it had scriptural warrant. As actually proposed it admits a false conversion reading. The true intended sense and the decision about wording have different conditions. SCTA pl-l3d5c2-d1e117, pl-l3d5c2-d1e126. -/
theorem a_true_incarnation_and_a_possible_reading_as_conversion_give_distinct_verdicts_on_the_unattested_abstract_formula {Nature Person Sense : Type}
    (divine human : Nature)
    (word : Person)
    (unionSense conversionSense : Sense)
    (united : Person → Nature → Nature → Prop)
    (available accurate : Sense → Prop)
    (scripturallyAttested : Prop)
    (union : united word divine human)
    (distinct : divine ≠ human)
    (intended : available unionSense)
    (heard : available conversionSense)
    (unionReading : accurate unionSense ↔ united word divine human)
    (conversionReading : accurate conversionSense → divine = human)
    (silence : ¬ scripturallyAttested) :
    (available unionSense ∧ accurate unionSense) ∧ (¬ scripturallyAttested ∧ ¬ (∀ r, available r → accurate r)) ∧ ¬ (∀ p x y, united p x y → x = y) := by
  have natural := union_of_natures_in_one_person_does_not_require_conversion_of_either_nature divine human word united union distinct
  have falseReading := fun h => distinct (conversionReading h)
  exact ⟨⟨intended, unionReading.2 natural.1⟩, ⟨silence, fun every => falseReading (every conversionSense heard)⟩, natural.2⟩

/-- III.5. Lombard distinguishes uniting humanity to the divine nature in the Son from receiving it within ones own personal singularity. The latter is needed for the concrete predication the Son is man. SCTA pl-l3d5c2-d1e133, pl-l3d5c2-d1e136. -/
theorem the_union_of_the_two_natures_does_not_give_the_divine_nature_the_personal_singularity_in_which_the_word_is_man {Subject : Type}
    (son divinity : Subject)
    (unitedToHumanity receivedIntoOwnPerson calledMan : Subject → Prop)
    (joined : unitedToHumanity son ∧ unitedToHumanity divinity)
    (personal : receivedIntoOwnPerson son)
    (nature : ¬ receivedIntoOwnPerson divinity)
    (concrete : ∀ x, calledMan x ↔ unitedToHumanity x ∧ receivedIntoOwnPerson x) :
    (calledMan son ∧ ¬ calledMan divinity) ∧ (unitedToHumanity divinity ∧ ¬ (∀ x, unitedToHumanity x → calledMan x)) := by
  have man := (concrete son).2 ⟨joined.1, personal⟩
  have abstractTerm : ¬ calledMan divinity := fun h => nature ((concrete divinity).1 h).2
  exact ⟨⟨man, abstractTerm⟩, joined.2, fun all => abstractTerm (all divinity joined.2)⟩

/-- III.5. Flesh and soul are joined to each other at the very time they are united to the Word. The two unions are distinguished by their terms. Simultaneity does not collapse these relations or supply an earlier complete human person. SCTA pl-l3d5c3-d1e115. -/
theorem the_union_forming_the_humanity_and_the_union_to_the_word_can_be_simultaneous_without_being_one_relation {Union Term Time : Type}
    (constituting personal : Union)
    (bodySoulTerm wordTerm : Term)
    (endPoint : Union → Term)
    (instant : Union → Time)
    (earlier : Time → Time → Prop)
    (humanBond : endPoint constituting = bodySoulTerm)
    (personalBond : endPoint personal = wordTerm)
    (different : bodySoulTerm ≠ wordTerm)
    (together : instant constituting = instant personal)
    (strict : ∀ t, ¬ earlier t t) :
    (constituting ≠ personal ∧ instant constituting = instant personal) ∧ ¬ earlier (instant constituting) (instant personal) ∧ ¬ (∀ u v, instant u = instant v → u = v) := by
  have apart : constituting ≠ personal := fun same => different (humanBond.symm.trans ((congrArg endPoint same).trans personalBond))
  have notBefore : ¬ earlier (instant constituting) (instant personal) := together ▸ strict (instant personal)
  exact ⟨⟨apart, together⟩, notBefore, fun collapse => apart (collapse constituting personal together)⟩

/-- III.5. Lombard begins from the already proved simultaneity of flesh and soul in the union. Chapter 3 applies it to the proposed antecedent human person: the humanity does not wait for the Word as an already animated, independently standing human subject. SCTA pl-l3d5c1-d1e117, pl-l3d5c3-d1e115. -/
theorem the_prior_simultaneity_of_soul_and_flesh_leaves_no_intervening_animated_humanity_for_the_word_to_take_as_an_earlier_subject {Time : Type}
    (conception soulTaken fleshTaken : Time)
    (earlier : Time → Time → Prop)
    (flesh animated united : Time → Prop)
    (soul : soulTaken = conception)
    (body : fleshTaken = conception)
    (strict : ∀ t, ¬ earlier t t)
    (existsAt : flesh conception)
    (life : ∀ t, flesh t → animated t)
    (fromFirst : ∀ t, flesh t → united t) :
    (soulTaken = fleshTaken ∧ ¬ earlier soulTaken fleshTaken) ∧ (animated conception ∧ united conception) ∧ ¬ (∃ t, flesh t ∧ animated t ∧ ¬ united t) := by
  have dates := mediation_by_the_soul_does_not_put_its_assumption_at_an_earlier_time conception soulTaken fleshTaken earlier soul body strict
  have humanity := simultaneous_animation_and_assumption_exclude_an_intervening_unassumed_stage conception flesh animated united existsAt life fromFirst
  exact ⟨dates,humanity⟩

/-- III.5. John III.6 describes neither a part of deity nor a part of humanity. Each hypostasis has the full divinity. The whole human nature, including body and rational soul, is united to the Word alone. Compare the same source excerpted in I.19.9. SCTA pl-l3d5c1-d1e295, pl-l3d5c1-d1e304, pl-l3d5c1-d1e316. -/
theorem johns_two_wholes_place_every_human_constituent_in_the_words_union_while_the_father_has_the_whole_divine_nature {Person Perfection Part : Type}
    (father word : Person)
    (body soul : Part)
    (properShare assumesHumanity : Person → Prop)
    (intrinsic : Perfection → Prop)
    (possesses : Person → Perfection → Prop)
    (humanPart : Part → Prop)
    (unitedIn : Person → Part → Prop)
    (entire : ∀ p a, intrinsic a → possesses p a)
    (missing : ∀ p, properShare p → ∃ a, intrinsic a ∧ ¬ possesses p a)
    (distinct : father ≠ word)
    (incarnation : assumesHumanity word)
    (proper : ∀ p, assumesHumanity p → p = word)
    (humanity : humanPart body ∧ humanPart soul)
    (completeUnion : ∀ c, humanPart c → unitedIn word c) :
    (¬ properShare father ∧ ¬ properShare word) ∧ (unitedIn word body ∧ unitedIn word soul) ∧ (assumesHumanity word ∧ ¬ assumesHumanity father) := by
  have divine := particularity_of_the_hypostasis_can_coexist_with_the_whole_nature_and_an_act_proper_to_that_one_person father word properShare assumesHumanity intrinsic possesses entire missing distinct incarnation proper
  exact ⟨divine.1,⟨completeUnion body humanity.1,completeUnion soul humanity.2⟩,divine.2.1⟩

/-- III.5. The Master restricts saying that the divine nature is or became man, although he calls it incarnate. Others grant both expressions indifferently. Test a rule sufficient for reaching the reported usage against the Master’s expressly personal criterion. SCTA pl-l3d5c2-d1e133, pl-l3d5c2-d1e136, pl-l3d5c2-d1e139. -/
theorem a_wider_rule_for_the_name_man_and_the_masters_personal_rule_agree_on_the_union_but_diverge_on_the_divine_nature {Subject : Type}
    (son divinity : Subject)
    (united receivedIntoOwnPerson mastersMan broaderMan : Subject → Prop)
    (joined : united son ∧ united divinity)
    (personal : receivedIntoOwnPerson son)
    (nature : ¬ receivedIntoOwnPerson divinity)
    (masterRule : ∀ x, mastersMan x ↔ united x ∧ receivedIntoOwnPerson x)
    (wider : ∀ x, united x → broaderMan x) :
    (mastersMan son ∧ broaderMan son) ∧ (united divinity ∧ broaderMan divinity ∧ ¬ mastersMan divinity) ∧ ¬ (∀ x, broaderMan x ↔ mastersMan x) := by
  have masters := the_union_of_the_two_natures_does_not_give_the_divine_nature_the_personal_singularity_in_which_the_word_is_man son divinity united receivedIntoOwnPerson mastersMan joined personal nature masterRule
  have both := wider divinity joined.2
  exact ⟨⟨masters.1.1,wider son joined.1⟩,⟨masters.2.1,both,masters.1.2⟩,fun same => masters.1.2 ((same divinity).1 both)⟩

/-- III.5. In the four expressions proposed in the opening question, the Master first settles the personal assumption of a nature and excludes a person as assumed object under both subject descriptions. Those three decisions alone allow two contrary assignments to nature assumes nature. SCTA pl-l3d5c1-d1e117, pl-l3d5c1-d1e120, pl-l3d5c1-d1e123. -/
theorem the_three_undisputed_formulations_of_assumption_leave_the_nature_to_nature_formula_open {Expression : Type}
    (person nature : Expression)
    (terms : person ≠ nature) :
    (∃ reading : Expression → Expression → Prop, reading person nature ∧ ¬ reading person person ∧ ¬ reading nature person ∧ reading nature nature) ∧ (∃ reading : Expression → Expression → Prop, reading person nature ∧ ¬ reading person person ∧ ¬ reading nature person ∧ ¬ reading nature nature) := by
  constructor
  · exact ⟨fun _ b => b = nature,rfl,terms,terms,rfl⟩
  · exact ⟨fun a b => a = person ∧ b = nature,⟨rfl,rfl⟩,fun h => terms h.2,fun h => terms h.2,fun h => terms h.1.symm⟩

/-- III.5. The closure of the disputed readings interprets the exclusivity of the Son as personal. The common nature united in the Son permits the existential construal and excludes the distributive construal over each divine person. Thus being united in one and in every person receives opposite judgments on the same underlying facts. SCTA pl-l3d5c1-d1e286, pl-l3d5c1-d1e289. -/
theorem the_rival_readings_of_the_nature_assuming_agree_that_the_son_is_incarnate_but_differ_over_distribution_to_each_person {Person Nature : Type}
    (father son : Person)
    (deity : Nature)
    (hasNature unitedHere : Person → Nature → Prop)
    (inOne inAll : Prop)
    (shared : ∀ p, hasNature p deity)
    (incarnate : unitedHere son deity)
    (onlySon : ∀ p, unitedHere p deity → p = son)
    (distinct : father ≠ son)
    (oneReading : inOne ↔ (∃ p, hasNature p deity ∧ unitedHere p deity))
    (allReading : inAll ↔ (∀ p, hasNature p deity → unitedHere p deity)) :
    (inOne ∧ ¬ inAll) ∧ (hasNature father deity ∧ ¬ unitedHere father deity ∧ hasNature son deity ∧ unitedHere son deity) ∧ ¬ (inOne ↔ inAll) := by
  have scopes := the_whole_divine_nature_in_one_hypostasis_need_not_be_incarnate_in_every_hypostasis father son deity hasNature unitedHere shared incarnate onlySon distinct
  have one := oneReading.2 scopes.1
  have notAll : ¬ inAll := fun h => scopes.2 (allReading.1 h)
  exact ⟨⟨one,notAll⟩,⟨shared father,fun h => distinct (onlySon father h),shared son,incarnate⟩,fun same => notAll (same.1 one)⟩

/-- III.5. John of Damascus III.6 excludes both distribution of union to all divine hypostases and a collective union with all subsistences of humanity. III.11 distinguishes an assumed individual instance from a mental abstraction or the aggregate of instances. Lombard quotes the claim of union without either nature losing a part. SCTA pl-l3d5c1-d1e295, pl-l3d5c1-d1e304. -/
theorem the_damascenes_whole_to_whole_union_neither_unites_every_divine_person_to_the_incarnation_nor_assumes_each_human_individual {Divine HumanInstance : Type}
    (father son : Divine)
    (christsHumanity otherHumanity : HumanInstance)
    (united : Divine → HumanInstance → Prop)
    (complete : HumanInstance → Prop)
    (carried : united son christsHumanity)
    (integrity : complete christsHumanity)
    (otherComplete : complete otherHumanity)
    (personal : ∀ d h, united d h → d = son)
    (particular : ∀ d h, united d h → h = christsHumanity)
    (distinct : father ≠ son)
    (other : otherHumanity ≠ christsHumanity) :
    (complete christsHumanity ∧ united son christsHumanity) ∧ (¬ united father christsHumanity ∧ ¬ united son otherHumanity) ∧ (¬ (∀ d, united d christsHumanity) ∧ ¬ (∀ h, complete h → united son h)) := by
  have fatherCase : ¬ united father christsHumanity := fun h => distinct (personal father christsHumanity h)
  have otherCase : ¬ united son otherHumanity := fun h => other (particular son otherHumanity h)
  exact ⟨⟨integrity,carried⟩,⟨fatherCase,otherCase⟩,⟨fun all => fatherCase (all father),fun all => otherCase (all otherHumanity otherComplete)⟩⟩

end Lombard
