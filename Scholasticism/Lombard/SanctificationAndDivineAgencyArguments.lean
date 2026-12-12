import Scholasticism.Lombard.AssumptionAndCompleteHumanityArguments
namespace Lombard

/-- III.3.1–2. Distinct accounts of the fomes and their common consequence. SCTA pl-l3d3c1-d1e127, pl-l3d3c2-d1e117. -/
theorem both_accounts_of_the_fomes_exclude_a_subsequent_occasion_of_sin {Person : Type}
    (mary : Person)
    (removed weakened occasion persists : Person → Prop)
    (schools : removed mary ∨ weakened mary)
    (first : ∀ p, removed p → ¬ occasion p)
    (second : ∀ p, weakened p → ¬ occasion p)
    (residue : ∀ p, weakened p → persists p) :
    ¬ occasion mary ∧ (weakened mary → persists mary ∧ ¬ occasion mary) := by
  have free := schools.elim (first mary) (second mary)
  exact ⟨free, fun weak => ⟨residue mary weak, free⟩⟩

/-- III.3.3. The paired cases show that common material lineage does not suffice for being tithed in Abraham. SCTA pl-l3d3c3-d1e117, pl-l3d3c3-d1e120, pl-l3d3c3-d1e123. -/
theorem levi_and_christ_share_lineage_without_sharing_the_levitical_tithe {Person : Type}
    (levi christ : Person)
    (lineage seminal tithed : Person → Prop)
    (common : lineage levi ∧ lineage christ)
    (levite : seminal levi)
    (exception : ¬ seminal christ)
    (necessary : ∀ p, tithed p → seminal p)
    (attribution : ∀ p, lineage p → seminal p → tithed p) :
    (tithed levi ∧ ¬ tithed christ) ∧ ¬ (∀ p, lineage p → tithed p) := by
  have exempt := material_descent_does_not_make_christ_tithed_in_abraham christ lineage seminal tithed common.2 exception necessary
  exact ⟨⟨attribution levi common.1 levite, exempt.2⟩, fun purported => exempt.2 (purported christ exempt.1)⟩

/-- III.3.4. Later visibility in the temple allegory does not supply a terminus for the personal union. SCTA pl-l3d3c4-d1e129, pl-l3d3c4-d1e145, pl-l3d3c4-d1e148. -/
theorem later_visibility_of_members_does_not_postpone_their_assumption {Time : Type}
    (beginning later : Time)
    (united visible : Time → Prop)
    (before : Time → Time → Prop)
    (onset : united beginning)
    (small : ¬ visible beginning)
    (developed : visible later)
    (sequence : before beginning later) :
    (before beginning later ∧ visible later) ∧ ¬ (∀ t, united t → visible t) := by
  exact ⟨⟨sequence, developed⟩, fun visibility => small (visibility beginning onset)⟩

/-- III.4.1 invokes III.1.3. Naming the Spirit leaves the Father acting in the very union whose recipient is the Son. SCTA pl-l3d4c1-d1e117, pl-l3d4c1-d1e120, pl-l3d4c1-d1e132. -/
theorem attribution_to_the_spirit_is_compatible_with_the_fathers_agency_in_the_same_union {Person : Type}
    (father son spirit : Person)
    (effectsUnion : Person → Person → Prop)
    (named : Person → Prop)
    (agents : ∀ p, effectsUnion p son)
    (oneRecipient : ∀ p q, effectsUnion p q → q = son)
    (persons : father ≠ son)
    (textNames : named spirit)
    (designation : ¬ named father) :
    (named spirit ∧ effectsUnion spirit son) ∧ (effectsUnion father son ∧ ¬ named father) := by
  have work := all_three_can_effect_an_assumption_with_one_personal_recipient father son spirit effectsUnion agents oneRecipient persons
  exact ⟨⟨textNames, work.1.2⟩, work.1.1, designation⟩

/-- III.4.2. Ambrose eliminates an interpretation by its material consequence. SCTA pl-l3d4c2-d1e115, pl-l3d4c2-d1e149, pl-l3d4c2-d1e152, pl-l3d4c2-d1e155, pl-l3d4c2-d1e163. -/
theorem substantial_origin_is_excluded_where_it_would_convert_the_spirit_into_flesh
    (fromSubstance fromPower conversion fatherhood : Prop)
    (alternatives : fromSubstance ∨ fromPower)
    (material : fromSubstance → conversion)
    (unchanged : ¬ conversion)
    (paternity : fatherhood → fromSubstance) :
    fromPower ∧ ¬ fatherhood := by
  have immaterial : ¬ fromSubstance := fun h => unchanged (material h)
  exact ⟨alternatives.resolve_left immaterial, fun h => immaterial (paternity h)⟩

/-- III.4.3. Davidic descent through Mary does not entail immediate male generation. SCTA pl-l3d4c3-d1e117, pl-l3d4c3-d1e129, pl-l3d4c3-d1e138. -/
theorem davidic_material_descent_is_compatible_with_absence_of_a_human_father_at_conception {Person : Type}
    (mary child : Person)
    (davidic fromMaleSeed : Person → Prop)
    (takesFlesh : Person → Person → Prop)
    (maternal : davidic mary)
    (flesh : takesFlesh child mary)
    (transmission : ∀ x y, takesFlesh x y → davidic y → davidic x)
    (virginal : ¬ fromMaleSeed child) :
    davidic child ∧ ¬ (∀ p, davidic p → fromMaleSeed p) := by
  have descends := transmission child mary flesh maternal
  exact ⟨descends, fun common => virginal (common child descends)⟩

/-- III.3. Romans 8 is interpreted by common passibility together with a difference in guilt. SCTA pl-l3d3c1-d1e120, pl-l3d3c4-d1e117, pl-l3d3c4-d1e120. -/
theorem likeness_in_passibility_does_not_transmit_the_guilt_of_sinful_flesh {Flesh : Type}
    (christs ours : Flesh)
    (passible liable :  Flesh → Prop)
    (suffering : passible christs ∧ passible ours)
    (difference : ¬ liable christs ∧ liable ours) :
    (∃ x y, passible x ∧ passible y ∧ liable y ∧ ¬ liable x) ∧ christs ≠ ours := by
  exact ⟨⟨christs, ours, suffering.1, suffering.2, difference.2, difference.1⟩, fun h => difference.1 (h ▸ difference.2)⟩

/-- III.3. John distinguishes the divine and bodily respects of presence while retaining one subject. SCTA pl-l3d3c4-d1e154. -/
theorem bodily_circumscription_and_divine_presence_can_belong_to_the_same_word {Person Place : Type}
    (word : Person)
    (womb elsewhere : Place)
    (bodily divinePresence : Person → Place → Prop)
    (incarnate : bodily word womb)
    (circumscription : ¬ bodily word elsewhere)
    (uncircumscribed : ∀ p, divinePresence word p) :
    divinePresence word womb ∧ (∃ p, divinePresence word p ∧ ¬ bodily word p) ∧ womb ≠ elsewhere := by
  exact ⟨uncircumscribed womb, ⟨elsewhere, uncircumscribed elsewhere, circumscription⟩, fun h => circumscription (h ▸ incarnate)⟩

/-- III.4. Augustine tests both directions on baptismal water and adoption. SCTA pl-l3d4c2-d1e130. -/
theorem birth_from_and_being_called_a_child_fail_to_imply_each_other {Being : Type}
    (baptized water adopted adopter : Being)
    (bornFrom calledChildOf : Being → Being → Prop)
    (washing : bornFrom baptized water)
    (designation : ¬ calledChildOf baptized water)
    (adoption : calledChildOf adopted adopter)
    (birth : ¬ bornFrom adopted adopter) :
    ¬ (∀ x y, bornFrom x y → calledChildOf x y) ∧ ¬ (∀ x y, calledChildOf x y → bornFrom x y) := by
  exact ⟨fun rule => designation (rule baptized water washing), fun rule => birth (rule adopted adopter adoption)⟩

/-- III.3. John Damascene places formed human flesh, rational animation and belonging to the Word together. SCTA pl-l3d3c1-d1e136. -/
theorem simultaneous_animation_and_assumption_exclude_an_intervening_unassumed_stage {Stage : Type}
    (conception : Stage)
    (humanFlesh animated assumed : Stage → Prop)
    (existsAt : humanFlesh conception)
    (animation : ∀ t, humanFlesh t → animated t)
    (union : ∀ t, humanFlesh t → assumed t) :
    (animated conception ∧ assumed conception) ∧ ¬ (∃ t, humanFlesh t ∧ animated t ∧ ¬ assumed t) := by
  refine ⟨⟨animation conception existsAt, union conception existsAt⟩, ?_⟩
  rintro ⟨t, flesh, _, separate⟩
  exact separate (union t flesh)

/-- III.4. Augustine interprets conception by the Spirit as signifying gratuitous union from the beginning of human existence. SCTA pl-l3d4c2-d1e130. -/
theorem the_presence_of_union_throughout_the_assumed_human_life_excludes_antecedent_merit_for_the_union {Time : Type}
    (humanExists united earnsUnion : Time → Prop)
    (fromFirst : ∀ t, humanExists t → united t)
    (priorMerit : ∀ t, earnsUnion t → humanExists t ∧ ¬ united t) :
    ¬ (∃ t, earnsUnion t) := by
  rintro ⟨t, earning⟩
  obtain ⟨alive, before⟩ := priorMerit t earning
  exact before (fromFirst t alive)

/-- III.4. Augustine describes grace as connatural to the assumed human being in a qualified sense and relates the Spirit as Gift to the gratuitous assumption. SCTA pl-l3d4c2-d1e130. -/
theorem grace_accompanies_every_stage_of_the_assumed_human_life_and_excludes_sin_without_antecedent_merit {Stage : Type}
    (human united earnsUnion graced canSin : Stage → Prop)
    (fromFirst : ∀ t, human t → united t)
    (priorMerit : ∀ t, earnsUnion t → human t ∧ ¬ united t)
    (gift : ∀ t, united t → graced t)
    (security : ∀ t, graced t → ¬ canSin t) :
    (∀ t, human t → graced t ∧ ¬ canSin t) ∧ ¬ (∃ t, earnsUnion t) := by
  have noMerit := the_presence_of_union_throughout_the_assumed_human_life_excludes_antecedent_merit_for_the_union human united earnsUnion fromFirst priorMerit
  refine ⟨?_, noMerit⟩
  intro t living
  have bestowed := gift t (fromFirst t living)
  exact ⟨bestowed, security t bestowed⟩

/-- III.3. The conclusion explicitly recalls III.2 on simultaneity and adds the distinction between the extraordinary mode of generation and the nature of the flesh received from Mary. SCTA pl-l3d3c1-d1e117, pl-l3d3c1-d1e120, pl-l3d3c1-d1e136, pl-l3d3c1-d1e145. -/
theorem simultaneous_assumption_and_virginal_conception_leave_christs_flesh_of_the_same_nature_as_ours {Time Flesh Nature : Type}
    (beginning accession : Time)
    (flesh ordinary : Flesh)
    (nature : Flesh → Nature)
    (human celestial aerial : Nature)
    (conceived united : Time → Prop)
    (atOrAfter : Time → Time → Prop)
    (virginal withoutSin : Flesh → Prop)
    (orderOfConception : ∀ t, conceived t → atOrAfter t beginning)
    (same : beginning = accession)
    (unionLaw : ∀ t, atOrAfter t accession → united t)
    (commonStock : nature flesh = nature ordinary)
    (ours : nature ordinary = human)
    (heavenlyDifferent : human ≠ celestial)
    (aerialDifferent : human ≠ aerial)
    (mode : virginal flesh)
    (purity : withoutSin flesh) :
    (¬ (∃ t, conceived t ∧ ¬ united t)) ∧ (virginal flesh ∧ withoutSin flesh) ∧ (nature flesh = human ∧ nature flesh ≠ celestial ∧ nature flesh ≠ aerial) := by
  have throughout := conception_leaves_no_unassumed_flesh_interval conceived united beginning accession atOrAfter orderOfConception same unionLaw
  have shared := commonStock.trans ours
  exact ⟨throughout, ⟨mode, purity⟩, shared, fun h => heavenlyDifferent (shared.symm.trans h), fun h => aerialDifferent (shared.symm.trans h)⟩

/-- III.3. The witnesses both exempt Mary from interrogation. One asks what more grace she received, while the affirmative construction takes her motherhood of the sinless child as evidence of a greater gift for victory over sin. The absence of this positive inference in the interrogative wording does not deny grace itself. SCTA pl-l3d3c2-d1e117. -/
theorem the_question_about_the_measure_of_grace_and_the_affirmative_marian_reading_share_the_exception_but_differ_about_the_inference {Reading : Type}
    (openQuestion affirmative : Reading)
    (reserves raisesQuestion infersAdditionalGift : Reading → Prop)
    (common : reserves openQuestion ∧ reserves affirmative)
    (interrogative : raisesQuestion openQuestion)
    (force : ∀ r, raisesQuestion r → ¬ infersAdditionalGift r)
    (scholastic : infersAdditionalGift affirmative) :
    (reserves openQuestion ∧ reserves affirmative ∧ openQuestion ≠ affirmative) ∧ ¬ (∀ r, reserves r → infersAdditionalGift r) ∧ ¬ (∀ r, reserves r → ¬ infersAdditionalGift r) ∧ ¬ raisesQuestion affirmative := by
  have openForce := force openQuestion interrogative
  have distinct : openQuestion ≠ affirmative := fun same => openForce (same ▸ scholastic)
  exact ⟨⟨common.1,common.2,distinct⟩,(fun all => openForce (all openQuestion common.1)),(fun all => all affirmative common.2 scholastic),fun ask => force affirmative ask scholastic⟩

/-- III.3. After excepting Mary, Augustine puts the confession of 1 John 1:8 to Pelagius’s remaining exemplars. Sincere confession admits a fault, while a false confession would itself be a fault. He rejects humility grounded in a falsehood. SCTA pl-l3d3c2-d1e117. -/
theorem whether_the_other_saints_confess_their_faults_truthfully_or_falsely_their_confession_cannot_establish_their_sinlessness {Person : Type}
    (mary respondent : Person)
    (interrogated confesses isTrue hasFault : Person → Prop)
    (group : interrogated respondent)
    (exception : ¬ interrogated mary)
    (john : ∀ p, interrogated p → confesses p)
    (truthful : ∀ p, confesses p → isTrue p → hasFault p)
    (lying : ∀ p, confesses p → ¬ isTrue p → hasFault p) :
    (∀ p, interrogated p → hasFault p) ∧ (respondent ≠ mary ∧ hasFault respondent) ∧ ¬ (∀ p, interrogated p → ¬ hasFault p) := by
  have all : ∀ p, interrogated p → hasFault p := by
    intro p tested
    have testimony := john p tested
    by_cases honest : isTrue p
    · exact truthful p testimony honest
    · exact lying p testimony honest
  exact ⟨all,⟨(fun same => exception (same ▸ group)),all respondent group⟩,fun clean => clean respondent group (all respondent group)⟩

/-- III.3. At the end of the same paragraph Fulgentius II.17 identifies the child with the Lord of creation and Augustine XIII.18.23 identifies his descent as descent in stock without inherited crime. Both points depend on positive claims beyond the exclusion from questioning. SCTA pl-l3d3c2-d1e117. -/
theorem the_lord_whom_the_virgin_bears_precedes_his_human_birth_and_his_descent_from_adam_need_not_convey_adams_fault {Person : Type}
    (child mother : Person)
    (earlier birth : Nat)
    (lord bornAt : Person → Nat → Prop)
    (fromAdam inheritedCrime conceivedByDesire : Person → Prop)
    (order : earlier < birth)
    (reign : lord child earlier)
    (nativity : bornAt child birth)
    (stock : fromAdam mother ∧ fromAdam child)
    (virginal : ¬ conceivedByDesire child)
    (transmission : ∀ p, inheritedCrime p → conceivedByDesire p) :
    (bornAt child birth ∧ (∃ t, t < birth ∧ lord child t)) ∧ (fromAdam mother ∧ fromAdam child ∧ ¬ inheritedCrime child) ∧ ¬ (∀ p, fromAdam p → inheritedCrime p) := by
  have free : ¬ inheritedCrime child := fun fault => virginal (transmission child fault)
  exact ⟨⟨nativity,⟨earlier,order,reign⟩⟩,⟨stock.1,stock.2,free⟩,fun all => free (all child stock.2)⟩

/-- III.3. Augustine explicitly says Mary was in Abraham in the ordinary seminal mode in which Christ was not. Her child shares material descent through her without copying that mode. This reinforces the attribution of tithing to Levi and concerns neither transmission nor creation of an individual soul. SCTA pl-l3d3c3-d1e123. -/
theorem the_different_modes_of_descent_in_mary_and_her_son_explain_why_only_levi_is_named_under_abrahams_tithe {Person : Type}
    (mary levi child : Person)
    (lineage seminal tithed : Person → Prop)
    (motherOf : Person → Person → Prop)
    (stock : lineage levi ∧ lineage child)
    (levite : seminal levi)
    (virgin : seminal mary ∧ ¬ seminal child)
    (birth : motherOf mary child)
    (necessary : ∀ p, tithed p → seminal p)
    (attribution : ∀ p, lineage p → seminal p → tithed p) :
    (tithed levi ∧ ¬ tithed child) ∧ ¬ (∀ p q, motherOf p q → seminal p → seminal q) ∧ ¬ (∀ p, lineage p → tithed p) := by
  have outcome := levi_and_christ_share_lineage_without_sharing_the_levitical_tithe levi child lineage seminal tithed stock levite virgin.2 necessary attribution
  exact ⟨outcome.1,(fun inherited => virgin.2 (inherited mary child birth virgin.1)),outcome.2⟩

end Lombard
