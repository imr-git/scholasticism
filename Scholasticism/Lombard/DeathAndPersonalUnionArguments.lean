import Scholasticism.Lombard.CaptivityAndAgentsOfRedemptionArguments
namespace Lombard

/-- III.21.1. Timing of the living cry excludes the proposed interpretation of abandonment. SCTA pl-l3d21c1-d1e120, pl-l3d21c1-d1e130, pl-l3d21c1-d1e142, pl-l3d21c1-d1e160. -/
theorem the_living_cry_of_abandonment_cannot_mean_that_the_personal_union_has_ended {Time : Type}
    (cry : Time)
    (living human united abandoned : Time → Prop)
    (life : living cry)
    (incarnate : human cry)
    (abiding : ∀ t, living t → human t → united t)
    (saying : abandoned cry) :
    united cry ∧ ¬ (∀ t, abandoned t → ¬ united t) := by
  have union := abiding cry life incarnate
  exact ⟨union, fun define => define cry saying union⟩

/-- III.21.1. A reading of renewed assumption that would require loss of the soul conflicts with the conceded premise. SCTA pl-l3d21c1-d1e166, pl-l3d21c1-d1e172, pl-l3d21c1-d1e176. -/
theorem reassuming_the_whole_man_as_a_new_personal_union_would_require_losing_the_soul {Part : Type}
    (soul flesh : Part)
    (partOfWhole lost : Part → Prop)
    (newPersonalUnion : Prop)
    (both : partOfWhole soul ∧ partOfWhole flesh)
    (whole : newPersonalUnion → ∀ p, partOfWhole p → lost p)
    (abiding : ¬ lost soul) :
    ¬ newPersonalUnion := by
  intro renewed
  exact abiding (whole renewed soul both.1)

/-- III.21.2. Affirmation and denial of death of one person under distinct respects. SCTA pl-l3d21c2-d1e117, pl-l3d21c2-d1e123, pl-l3d21c2-d1e132, pl-l3d21c2-d1e148, pl-l3d21c2-d1e157, pl-l3d21c2-d1e163, pl-l3d21c2-d1e166. -/
theorem the_one_who_dies_according_to_flesh_can_be_impassible_in_divinity {Respect Person : Type}
    (flesh deity : Respect)
    (son : Person)
    (dies : Person → Respect → Prop)
    (bodily : dies son flesh)
    (impassible : ¬ dies son deity) :
    flesh ≠ deity ∧ (∃ r, dies son r) ∧ ¬ (∀ r, dies son r) := by
  exact ⟨fun eq => impassible (eq ▸ bodily), ⟨flesh, bodily⟩, fun all => impassible (all deity)⟩

/-- III.22.1. The proposed alternatives exclude the intermediate state by presupposing life or resurrection. SCTA pl-l3d22c1-d1e115, pl-l3d22c1-d1e118, pl-l3d22c1-d1e121, pl-l3d22c1-d1e125, pl-l3d22c1-d1e137, pl-l3d22c1-d1e149. -/
theorem the_dead_christ_is_a_counterexample_to_the_proposed_mortal_or_glorified_dilemma {Stage : Type}
    (triduum : Stage)
    (human mortal immortal living risen : Stage → Prop)
    (abiding : human triduum)
    (deceased : ¬ living triduum)
    (beforeRising : ¬ risen triduum)
    (liability : ∀ t, mortal t → living t)
    (glory : ∀ t, immortal t → risen t) :
    human triduum ∧ ¬ (∀ t, human t → mortal t ∨ immortal t) := by
  exact ⟨abiding, fun exhaust => (exhaust triduum abiding).elim (fun m => deceased (liability triduum m)) (fun i => beforeRising (glory triduum i))⟩

/-- III.22.2–3. Distinct places of constituents do not distribute their personal union over distinct persons. SCTA pl-l3d22c2-d1e115, pl-l3d22c2-d1e118, pl-l3d22c2-d1e121, pl-l3d22c2-d1e125, pl-l3d22c2-d1e128, pl-l3d22c2-d1e131, pl-l3d22c2-d1e134, pl-l3d22c2-d1e143, pl-l3d22c2-d1e161. -/
theorem different_locations_of_soul_and_body_do_not_require_two_personal_subjects {Person Part Place : Type}
    (word : Person)
    (body soul : Part)
    (tomb below : Place)
    (whereAt : Part → Place)
    (subject : Part → Person)
    (burial : whereAt body = tomb)
    (descent : whereAt soul = below)
    (places : tomb ≠ below)
    (flesh : subject body = word)
    (spirit : subject soul = word) :
    whereAt body ≠ whereAt soul ∧ subject body = subject soul := by
  exact ⟨fun same => places (burial.symm.trans (same.trans descent)), flesh.trans spirit.symm⟩

/-- III.22.4. Personal substitution preserves a qualified predicate without transferring it to another nature. SCTA pl-l3d22c4-d1e115, pl-l3d22c4-d1e118, pl-l3d22c4-d1e121, pl-l3d22c4-d1e125. -/
theorem one_personal_referent_allows_either_title_without_assigning_crucifixion_to_divinity {Person Respect : Type}
    (sonOfMan sonOfGod : Person)
    (human divine : Respect)
    (crucified : Person → Respect → Prop)
    (identity : sonOfMan = sonOfGod)
    (passion : crucified sonOfMan human)
    (impassible : ¬ crucified sonOfGod divine) :
    crucified sonOfGod human ∧ ¬ crucified sonOfMan divine := by
  exact ⟨identity ▸ passion, fun h => impassible (identity ▸ h)⟩

/-- III.21. If undergoing death abolished all power to give life, the power that the cited text expressly ascribes to the Word would cease. SCTA pl-l3d21c1-d1e200, pl-l3d21c1-d1e209, pl-l3d21c1-d1e221. -/
theorem the_loss_of_human_life_does_not_end_the_sources_power_to_give_life {Subject : Type}
    (word : Subject)
    (undergoesDeath givesLife : Subject → Prop)
    (humanDeath : undergoesDeath word)
    (continuingPower : givesLife word) :
    ¬ (∀ p, undergoesDeath p → ¬ givesLife p) := by
  exact fun universal => universal word humanDeath continuingPower

/-- III.22. The two attested natures each give a counterexample to the claim that the other exhausts all the natures in which the one Christ subsists. SCTA pl-l3d22c3-d1e130, pl-l3d22c3-d1e134, pl-l3d22c3-d1e156, pl-l3d22c3-d1e162, pl-l3d22c3-d1e174. -/
theorem the_whole_person_under_a_nature_description_need_not_have_that_nature_alone {Person Nature : Type}
    (christ : Person)
    (divine human : Nature)
    (subsistsIn : Person → Nature → Prop)
    (deity : subsistsIn christ divine)
    (humanity : subsistsIn christ human)
    (different : divine ≠ human) :
    ¬ (∀ n, subsistsIn christ n → n = divine) ∧ ¬ (∀ n, subsistsIn christ n → n = human) := by
  exact ⟨fun onlyDivine => different (onlyDivine human humanity).symm, fun onlyHuman => different (onlyHuman divine deity)⟩

/-- III.21. Lombard couples the timing of abandonment with a counterfactual about withholding protection. SCTA pl-l3d21c1-d1e142. -/
theorem the_actual_death_excludes_the_exercise_of_the_protection_that_would_have_prevented_it
    (died exertedProtection united : Prop)
    (passion : died)
    (rescue : exertedProtection → ¬ died)
    (continuity : united) :
    ¬ exertedProtection ∧ united ∧ ¬ (¬ exertedProtection → ¬ united) := by
  have withheld : ¬ exertedProtection := fun exerted => rescue exerted passion
  exact ⟨withheld, continuity, fun departure => departure withheld continuity⟩

/-- III.21. The Levitical typology and Hesychius’s explanation distinguish literal motion of the sign and the restraint signified. SCTA pl-l3d21c1-d1e142. -/
theorem the_goats_signify_distinct_natures_in_one_person_without_ascribing_a_change_of_place_to_divinity {Sign Nature Person : Type}
    (offered sentAway : Sign)
    (human divine : Nature)
    (christ : Person)
    (signifies : Sign → Nature)
    (whose : Nature → Person)
    (moved : Sign → Prop)
    (changedPlace : Nature → Prop)
    (sacrifice : signifies offered = human)
    (dismissal : signifies sentAway = divine)
    (natures : human ≠ divine)
    (assumption : whose human = christ)
    (godhead : whose divine = christ)
    (departure : moved sentAway)
    (immobility : ¬ changedPlace divine) :
    (offered ≠ sentAway ∧ whose (signifies offered) = whose (signifies sentAway)) ∧ ¬ (∀ s, moved s → changedPlace (signifies s)) := by
  have distinct : offered ≠ sentAway := fun same => natures (sacrifice.symm.trans ((congrArg signifies same).trans dismissal))
  have samePerson : whose (signifies offered) = whose (signifies sentAway) := by rw [sacrifice, dismissal, assumption, godhead]
  exact ⟨⟨distinct, samePerson⟩, fun all => immobility (dismissal ▸ all sentAway departure)⟩

/-- Lombard, Sentences III.22 c.1: the Word is called man because it
retains the assumed soul and flesh. This predicate applies to the Word,
whose assumption is being traced. SCTA pl-l3d22c1-d1e137, pl-l3d22c1-d1e149. -/
def ManByAssumption {Stage Part : Type} (heldByWord : Stage → Part → Prop)
    (soul flesh : Part) (t : Stage) : Prop :=
  heldByWord t soul ∧ heldByWord t flesh

/-- III.22 c.1 names two distinct unions. One is personal assumption
of each constituent, the other is the living union of the constituents with
one another. The latter ceases in death. The rule for the ordinary man,
illustrated by Martin or John, is not applied to the Word by Lombard.
SCTA pl-l3d22c1-d1e137, pl-l3d22c1-d1e149. -/
theorem the_word_retains_both_assumed_parts_while_death_ends_their_union_with_each_other {Stage Part : Type}
    (living triduum : Stage) (soul flesh : Part)
    (heldByWord : Stage → Part → Prop) (soulInformsFlesh : Stage → Prop)
    (assumption : ManByAssumption heldByWord soul flesh living)
    (retained : ∀ p, heldByWord living p → heldByWord triduum p)
    (life : soulInformsFlesh living) (death : ¬ soulInformsFlesh triduum) :
    ManByAssumption heldByWord soul flesh triduum ∧
      ¬ soulInformsFlesh triduum ∧ living ≠ triduum ∧
      ¬ (∀ t, ManByAssumption heldByWord soul flesh t → soulInformsFlesh t) := by
  have stillAssumed : ManByAssumption heldByWord soul flesh triduum :=
    ⟨retained soul assumption.1, retained flesh assumption.2⟩
  exact ⟨stillAssumed, death, fun same => death (same ▸ life),
    fun universal => death (universal triduum stillAssumed)⟩

/-- III.21. Ambrose offers two interpretations of the loud voice before his wording about separation. The Master answers the objection drawn from that wording by taking seriously the time of the living cry. SCTA pl-l3d21c1-d1e130, pl-l3d21c1-d1e142. -/
theorem the_profession_and_the_abandonment_readings_of_the_loud_cry_allow_an_abiding_personal_union {Time Reading : Type}
    (moment : Time)
    (profession withdrawal : Reading)
    (permitted : Reading → Prop)
    (living human united abandoned : Time → Prop)
    (meansBrokenUnion : Reading → Prop)
    (first : permitted profession)
    (second : permitted withdrawal)
    (life : living moment)
    (incarnate : human moment)
    (abiding : ∀ t, living t → human t → united t)
    (saying : abandoned moment)
    (strong : meansBrokenUnion withdrawal → (∀ t, abandoned t → ¬ united t)) :
    (permitted profession ∧ permitted withdrawal) ∧ (united moment ∧ ¬ meansBrokenUnion withdrawal) := by
  have atCry := the_living_cry_of_abandonment_cannot_mean_that_the_personal_union_has_ended moment living human united abandoned life incarnate abiding saying
  exact ⟨⟨first,second⟩,atCry.1,fun interpretation => atCry.2 (strong interpretation)⟩

/-- III.21. In Luke 23 and Matthew 27 Ambrose distinguishes entrusting a deposit to a keeper from losing it, and voluntary dismissal from an involuntary loss. SCTA pl-l3d21c1-d1e130, pl-l3d21c1-d1e221. -/
theorem christs_commending_and_giving_up_the_spirit_ground_preservation_and_voluntary_surrender_in_ambrose {Act : Type}
    (commend release : Act)
    (entrusted kept lost dismissed voluntary involuntary : Act → Prop)
    (prayer : entrusted commend)
    (deposit : ∀ x, entrusted x → kept x)
    (security : ∀ x, kept x → ¬ lost x)
    (lastWord : dismissed release)
    (consent : ∀ x, dismissed x → voluntary x)
    (opposition : ∀ x, voluntary x → ¬ involuntary x) :
    (kept commend ∧ ¬ lost commend) ∧ (voluntary release ∧ ¬ involuntary release) := by
  have secure := deposit commend prayer
  have willing := consent release lastWord
  exact ⟨⟨secure,security commend secure⟩,willing,opposition release willing⟩

/-- III.21. Augustine explores three possible answers to who lays down the soul. Self-separation and the loss of an assumed part by the Word are each excluded before the act is assigned to the flesh. SCTA pl-l3d21c1-d1e185, pl-l3d21c1-d1e200. -/
theorem augustines_elimination_of_the_word_and_of_the_soul_itself_leaves_the_flesh_as_that_which_lays_down_the_soul {Part : Type}
    (word soul flesh : Part)
    (laysDown : Part → Prop)
    (separated : Part → Part → Prop)
    (alternatives : laysDown word ∨ laysDown soul ∨ laysDown flesh)
    (literal : ∀ p, laysDown p → separated p soul)
    (abiding : ¬ separated word soul)
    (self : ¬ separated soul soul) :
    (laysDown flesh ∧ separated flesh soul) ∧ (¬ laysDown word ∧ ¬ laysDown soul) ∧ (flesh ≠ soul ∧ flesh ≠ word) := by
  have notWord : ¬ laysDown word := fun h => abiding (literal word h)
  have notSoul : ¬ laysDown soul := fun h => self (literal soul h)
  have fromFlesh := alternatives.resolve_left notWord |>.resolve_left notSoul
  exact ⟨⟨fromFlesh,literal flesh fromFlesh⟩,⟨notWord,notSoul⟩,⟨fun same => notSoul (same ▸ fromFlesh),fun same => notWord (same ▸ fromFlesh)⟩⟩

/-- III.21. Augustine tests the shared predicate of laying down a life through the martyr described in First John. The two cases differ with respect to the power of taking that life back. SCTA pl-l3d21c1-d1e185, pl-l3d21c1-d1e200. -/
theorem the_martyrs_laying_down_of_life_does_not_entail_power_to_take_it_up_at_will {Person : Type}
    (christ martyr : Person)
    (laysLifeForOthers canResumeAtWill : Person → Prop)
    (passion : laysLifeForOthers christ)
    (brother : laysLifeForOthers martyr)
    (authority : canResumeAtWill christ)
    (limit : ¬ canResumeAtWill martyr) :
    (∃ x, laysLifeForOthers x ∧ canResumeAtWill x) ∧ (∃ x, laysLifeForOthers x ∧ ¬ canResumeAtWill x) ∧ ¬ (∀ x, laysLifeForOthers x → canResumeAtWill x) := by
  exact ⟨⟨christ,passion,authority⟩,⟨martyr,brother,limit⟩,fun rule => limit (rule martyr brother)⟩

/-- III.21. The Latin anathemas name body and soul and join two conditions concerning divine impassibility and truly human suffering. The Master reads the renewed assumption in this setting as restoration of the composite. SCTA pl-l3d21c1-d1e166, pl-l3d21c1-d1e172, pl-l3d21c1-d1e176. -/
theorem the_anathema_on_the_whole_man_requires_resurrection_of_body_and_soul_without_a_second_personal_union {Part : Type}
    (soul flesh : Part)
    (partOfWhole lost raisedWithWhole : Part → Prop)
    (newPersonalUnion wholeRaised : Prop)
    (both : partOfWhole soul ∧ partOfWhole flesh)
    (whole : newPersonalUnion → (∀ p, partOfWhole p → lost p))
    (abiding : ¬ lost soul)
    (resurrection : wholeRaised)
    (included : ∀ p, wholeRaised → partOfWhole p → raisedWithWhole p) :
    (raisedWithWhole soul ∧ raisedWithWhole flesh) ∧ ¬ newPersonalUnion := by
  have noNew := reassuming_the_whole_man_as_a_new_personal_union_would_require_losing_the_soul soul flesh partOfWhole lost newPersonalUnion both whole abiding
  exact ⟨⟨included soul resurrection both.1,included flesh resurrection both.2⟩,noNew⟩

/-- III.21. The Latin sequence names God, Son, a person of the Three, and Word. The personal predicate of suffering according to the assumed humanity is not distributive over all persons of the Trinity. SCTA pl-l3d21c2-d1e163. -/
theorem the_christological_subject_in_the_masters_sequence_of_titles_does_not_distribute_passion_to_every_divine_person {Person : Type}
    (son spirit : Person)
    (divinePerson assumed suffersInAssumedNature : Person → Prop)
    (persons : divinePerson son ∧ divinePerson spirit)
    (incarnate : assumed son)
    (exclusive : ¬ assumed spirit)
    (passion : ∀ p, assumed p → suffersInAssumedNature p)
    (ground : ∀ p, suffersInAssumedNature p → assumed p) :
    (divinePerson son ∧ suffersInAssumedNature son) ∧ (divinePerson spirit ∧ ¬ suffersInAssumedNature spirit) ∧ ¬ (∀ p, divinePerson p → suffersInAssumedNature p) := by
  have suffers := passion son incarnate
  have noTransfer : ¬ suffersInAssumedNature spirit := fun h => exclusive (ground spirit h)
  exact ⟨⟨persons.1,suffers⟩,⟨persons.2,noTransfer⟩,fun all => noTransfer (all spirit persons.2)⟩

/-- III.21. Augustine interprets the first-person report before the judge by the wrong done to the owner when the cloak is torn. Personal assumption then gives a stronger ground for the corresponding attribution. SCTA pl-l3d21c2-d1e123. -/
theorem the_insult_done_by_tearing_a_cloak_explains_a_personal_predication_without_identifying_bearer_and_garment {Bearer Object : Type}
    (wearer christ : Bearer)
    (cloak flesh : Object)
    (suffersInjury : Bearer → Prop)
    (directlyTorn : Object → Prop)
    (belongsTo personallyUnited : Object → Bearer → Prop)
    (suffersInOwnDivinity : Bearer → Prop)
    (tear : directlyTorn cloak)
    (owned : belongsTo cloak wearer)
    (injury : ∀ t p, directlyTorn t → belongsTo t p → suffersInjury p)
    (passion : directlyTorn flesh)
    (assumed : personallyUnited flesh christ)
    (stronger : ∀ t p, directlyTorn t → personallyUnited t p → suffersInjury p)
    (impassible : ¬ suffersInOwnDivinity christ) :
    (suffersInjury wearer ∧ suffersInjury christ) ∧ ¬ (∀ p, suffersInjury p → suffersInOwnDivinity p) := by
  have humanCase := injury cloak wearer tear owned
  have personalCase := stronger flesh christ passion assumed
  exact ⟨⟨humanCase,personalCase⟩,fun all => impassible (all christ personalCase)⟩

/-- III.22. Lombard restricts the objectors’ disjunction to the creaturely examples for which they assert it. His affirmative use in the triduum supplies a counterexample to generalizing that domain. Ambrose had originally upheld the belief in the Son’s generation on prophetic and apostolic testimony. SCTA pl-l3d22c1-d1e128. -/
theorem a_dilemma_that_exhausts_a_creaturely_use_of_man_requires_a_further_premise_before_it_can_exclude_the_masters_triduum_case {Stage : Type}
    (triduum : Stage)
    (human ordinaryGround mortal immortal living risen : Stage → Prop)
    (abiding : human triduum)
    (deceased : ¬ living triduum)
    (beforeRising : ¬ risen triduum)
    (liability : ∀ t, mortal t → living t)
    (glory : ∀ t, immortal t → risen t)
    (ordinary : ∀ t, ordinaryGround t → human t → mortal t ∨ immortal t) :
    (human triduum ∧ ¬ ordinaryGround triduum) ∧ ¬ (∀ t, human t → ordinaryGround t) ∧ ¬ (∀ t, human t → mortal t ∨ immortal t) := by
  have appeal := the_dead_christ_is_a_counterexample_to_the_proposed_mortal_or_glorified_dilemma triduum human mortal immortal living risen abiding deceased beforeRising liability glory
  have special : ¬ ordinaryGround triduum := by
    intro standard
    exact (ordinary triduum standard appeal.1).elim (fun m => deceased (liability triduum m)) (fun i => beforeRising (glory triduum i))
  exact ⟨⟨appeal.1,special⟩,fun every => special (every triduum appeal.1),appeal.2⟩

/-- III.22. Augustine grounds the reciprocal concrete titles by one assuming subject and his two natures. The cross is truly ascribed to the Lord of glory through the flesh. A different human such as Martin need not bear the divine title. Extending the claim to the time of death requires a further continuity premise. SCTA pl-l3d22c1-d1e140, pl-l3d22c1-d1e149. -/
theorem reciprocal_titles_of_the_assuming_son_do_not_license_the_converse_predication_about_every_human_person {Person Respect : Type}
    (sonOfMan lordOfGlory martin : Person)
    (human divine : Respect)
    (crucified : Person → Respect → Prop)
    (calledMan calledGod : Person → Prop)
    (identity : sonOfMan = lordOfGlory)
    (passion : crucified sonOfMan human)
    (impassible : ¬ crucified lordOfGlory divine)
    (humanTitle : calledMan sonOfMan)
    (divineTitle : calledGod lordOfGlory)
    (ordinaryHuman : calledMan martin)
    (ordinaryCreature : ¬ calledGod martin) :
    (calledGod sonOfMan ∧ calledMan lordOfGlory ∧ crucified lordOfGlory human ∧ ¬ crucified sonOfMan divine) ∧ ¬ (∀ p, calledMan p → calledGod p) := by
  have cross := one_personal_referent_allows_either_title_without_assigning_crucifixion_to_divinity sonOfMan lordOfGlory human divine crucified identity passion impassible
  exact ⟨⟨identity.symm ▸ divineTitle,identity ▸ humanTitle,cross⟩,fun every => ordinaryCreature (every martin ordinaryHuman)⟩

/-- III.22. Augustine reads the added words of John 3.13 as present-tense personal predication while Christ was speaking on earth. The same person has a locally determined bodily location and divine presence everywhere. The shorter Latin text still states descent, without the additional present-tense wording. SCTA pl-l3d22c4-d1e125. -/
theorem the_son_of_man_speaking_on_earth_can_be_in_heaven_without_the_bodily_speaker_occupying_both_places {Person Place : Type}
    (word sonOfMan : Person)
    (earth heaven : Place)
    (bodily divinePresence : Person → Place → Prop)
    (descended : Person → Prop)
    (identity : sonOfMan = word)
    (utterance : bodily word earth)
    (circumscription : ¬ bodily word heaven)
    (fullness : ∀ p, divinePresence word p)
    (descent : descended word) :
    (descended sonOfMan ∧ bodily sonOfMan earth ∧ divinePresence sonOfMan heaven ∧ ¬ bodily sonOfMan heaven) ∧ earth ≠ heaven ∧ ¬ (∀ p, divinePresence sonOfMan p → bodily sonOfMan p) := by
  subst sonOfMan
  have places := bodily_circumscription_and_divine_presence_can_belong_to_the_same_word word earth heaven bodily divinePresence utterance circumscription fullness
  exact ⟨⟨descent,utterance,fullness heaven,circumscription⟩,places.2.2,fun all => circumscription (all heaven (fullness heaven))⟩

/-- III.22. Aquinas’s exposition of the very words Lombard quotes considers a possible exclusion of every other ascender. Own power and a member’s dependence on the head give two distinguishable readings of the exclusivity. His further suggestion about the heaven of the Trinity concerns the thing named by heaven. SCTA pl-l3d22c4-d1e125. -/
theorem the_unique_ascent_by_ones_own_power_does_not_forbid_the_ascent_of_a_member_dependent_on_the_head {Person : Type}
    (christ member : Person)
    (goesUp byOwnPower : Person → Prop)
    (inBodyOf : Person → Person → Prop)
    (distinct : member ≠ christ)
    (ascents : goesUp christ ∧ goesUp member)
    (properPower : ∀ p, byOwnPower p ↔ p = christ)
    (memberOf : inBodyOf member christ) :
    (goesUp christ ∧ byOwnPower christ ∧ goesUp member ∧ ¬ byOwnPower member) ∧ (∃ p, p ≠ christ ∧ goesUp p ∧ inBodyOf p christ) ∧ ¬ (∀ p, goesUp p → p = christ) := by
  have own := (properPower christ).2 rfl
  have dependent := fun h => distinct ((properPower member).1 h)
  exact ⟨⟨ascents.1,own,ascents.2,dependent⟩,⟨member,distinct,ascents.2,memberOf⟩,fun onlyOne => distinct (onlyOne member ascents.2)⟩

/-- III.22. The closing reference to the sandal returns to the reading expressly given at III.2 c.2. Gregory distinguishes recognition of the incarnation in prophecy from exhaustive explanation of its manner. Albert and Aquinas apply the lacing, which joins the footwear, to unity in one person. SCTA pl-l3d22c4-d1e146. -/
theorem returning_to_the_baptists_image_can_close_an_inquiry_into_the_union_without_withdrawing_the_confession_of_the_union {Person Subject : Type}
    (baptist : Person)
    (fact manner : Subject)
    (holy : Person → Prop)
    (recognizes canInvestigate canUnfold : Person → Subject → Prop)
    (expectsCompleteAccount : Person → Prop)
    (fromWomb : holy baptist)
    (prophecy : recognizes baptist fact)
    (confessed : ¬ canInvestigate baptist manner)
    (explanation : ∀ p t, canUnfold p t → canInvestigate p t)
    (expectation : ∀ p, expectsCompleteAccount p → canUnfold p manner) :
    (holy baptist ∧ recognizes baptist fact ∧ ¬ expectsCompleteAccount baptist) ∧ ¬ (∀ p, holy p → recognizes p fact → expectsCompleteAccount p) := by
  have witness := the_baptist_can_recognize_the_incarnation_without_being_able_to_unfold_for_others_the_manner_of_the_union baptist fact manner holy recognizes canInvestigate canUnfold fromWomb prophecy confessed explanation
  have limit : ¬ expectsCompleteAccount baptist := fun claim => witness.1.2.2 (expectation baptist claim)
  exact ⟨⟨witness.1.1,witness.1.2.1,limit⟩,fun all => limit (all baptist witness.1.1 witness.1.2.1)⟩

/-- III.22. The literal accusation in Amos 2.1 concerns burning the Edomite ruler’s bones. The gloss reads the bones as the strong spiritual understanding within the letter. Albert and Aquinas read the Master’s epilogue as restraining exhaustive curiosity about the humanity’s mysteries. A reader can affirm a spiritual sense and still commit the second error. SCTA pl-l3d22c4-d1e146. -/
theorem two_allegories_of_the_bones_of_edom_address_different_dangers_in_the_reading_of_a_mystery {Reading : Type}
    (literalism curiosity : Reading)
    (recognizesSpiritual insistsOnDetail : Reading → Prop)
    (losesForce oversteps : Reading → Prop)
    (literalOnly : ¬ recognizesSpiritual literalism)
    (discernment : recognizesSpiritual curiosity)
    (inquiry : insistsOnDetail curiosity)
    (gloss : ∀ r, ¬ recognizesSpiritual r → losesForce r)
    (commentators : ∀ r, insistsOnDetail r → oversteps r) :
    (losesForce literalism ∧ oversteps curiosity ∧ literalism ≠ curiosity) ∧ ¬ (∀ r, recognizesSpiritual r → ¬ oversteps r) := by
  have erases := gloss literalism literalOnly
  have excess := commentators curiosity inquiry
  exact ⟨⟨erases,excess,(fun same => literalOnly (same ▸ discernment))⟩,fun all => all curiosity discernment excess⟩

end Lombard
