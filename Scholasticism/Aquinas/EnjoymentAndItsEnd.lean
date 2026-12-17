import Scholasticism.Lombard.EndsOfLoveArguments
import Scholasticism.Aquinas.MoralFruition

namespace Aquinas.EnjoymentAndItsEnd

/-- I–II.11.1 arg. 1, s.c., co. and ad 1. The end reached by an intellectual operation can itself be welcomed as good by appetite. The objection would need to transfer the execution of vision to every faculty that attains the end in any respect. -/
theorem intellectual_vision_and_appetitive_enjoyment_can_have_one_object_and_distinct_agents {Good Power : Type}
    (intellect will : Power)
    (vision : Good)
    (sees welcomes movesTo : Power → Good → Prop)
    (enjoys appetitive : Power → Prop)
    (endGood : Good → Prop)
    (intellectual : sees intellect vision)
    (delighted : welcomes will vision)
    (movement : movesTo will vision)
    (distinctTask : ¬ sees will vision)
    (fruition : enjoys will)
    (openFruit : ∀ x, enjoys x → ∃ g, endGood g ∧ welcomes x g)
    (delight : ∀ x g, endGood g → welcomes x g → appetitive x) :
    appetitive will ∧ intellect ≠ will ∧ (sees intellect vision ∧ movesTo will vision ∧ welcomes will vision) ∧ ¬ (∀ f g, welcomes f g → sees f g) := by
  have belongs := Aquinas.MoralFruition.fruition_belongs_to_appetite enjoys appetitive welcomes endGood will openFruit delight fruition
  exact ⟨belongs, fun e => distinctTask (e ▸ intellectual), ⟨intellectual, movement, delighted⟩, fun h => distinctTask (h _ _ delighted)⟩

/-- I–II.11.1 arg. 2 and ad 2. The special powers attain their proper goods by executing their respective acts. The common range of appetite includes both goods without assigning the work of hearing to sight. -/
theorem the_ends_of_sight_and_hearing_can_both_fall_within_one_appetites_range {Good Power : Type}
    (sight hearing appetite : Power)
    (color sound : Good)
    (executes seeks : Power → Good → Prop)
    (visible : executes sight color)
    (audible : executes hearing sound)
    (separate : ¬ executes sight sound)
    (common : ∀ f g, executes f g → seeks appetite g) :
    sight ≠ hearing ∧ color ≠ sound ∧ seeks appetite color ∧ seeks appetite sound ∧ ¬ (∀ g, seeks appetite g → executes sight g) := by
  have both := common _ _ audible
  exact ⟨fun h => separate (h ▸ audible), fun h => separate (h ▸ visible), common _ _ visible, both, fun h => separate (h _ both)⟩

/-- I–II.11.1 arg. 3 and ad 3. Perception presents an agreeable object. Actual delight includes the receptive act of complacency in what is presented. Two occasions distinguish the two conditions. -/
theorem perception_of_suitability_can_be_held_fixed_while_complacency_varies {Occasion : Type}
    (first second : Occasion)
    (perceives pleased delights : Occasion → Prop)
    (p : perceives first)
    (q : perceives second)
    (rest : pleased first)
    (lack : ¬ pleased second)
    (analysisOf : ∀ x, delights x ↔ perceives x ∧ pleased x) :
    delights first ∧ ¬ delights second ∧ first ≠ second ∧ ¬ (∀ x, perceives x → delights x) := by
  have no : ¬ delights second := fun h => lack ((analysisOf _).mp h).2
  exact ⟨(analysisOf _).mpr ⟨p,rest⟩, no, fun h => lack (h ▸ rest), fun h => no (h _ q)⟩

/-- I–II.11.2 arg. 3, s.c., co. and ad 3. A stone executes motion without cognitive appetite. In an animal enjoyment of food presupposes particular perception. Merely occupying a lower rank than intellect does not put both under the same classification. -/
theorem reaching_an_end_without_cognition_and_enjoying_food_supply_different_cases {Subject : Type}
    (stone beast : Subject)
    (executes enjoys commands knows : Subject → Prop)
    (motion : executes stone)
    (blind : ¬ knows stone)
    (food : enjoys beast)
    (appetite : ∀ x, enjoys x → commands x)
    (knowledge : ∀ x, commands x → knows x) :
    executes stone ∧ ¬ enjoys stone ∧ knows beast ∧ stone ≠ beast ∧ ¬ (∀ s, executes s → enjoys s) := by
  obtain ⟨reached,no⟩ := Aquinas.MoralFruition.execution_alone_does_not_amount_to_fruition executes enjoys commands knows stone motion blind appetite knowledge
  exact ⟨reached,no,knowledge _ (appetite _ food),fun e => no (e ▸ food),fun h => no (h _ reached)⟩

/-- I–II.11.2 arg. 1, s.c., co., ad 1 and ad 4. Enjoyment under the perfect description presupposes grasp of an end as such and free direction of action. An animal can perceive food and delight in it without either additional condition. -/
theorem perfect_and_imperfect_enjoyment_reconcile_the_two_augustinian_witnesses {Subject : Type}
    (human beast : Subject)
    (particular universal free delight : Subject → Prop)
    (inBroadSense perfected : Subject → Prop)
    (broad : ∀ x, inBroadSense x ↔ particular x ∧ delight x)
    (higher : ∀ x, perfected x ↔ inBroadSense x ∧ universal x ∧ free x)
    (h : particular human ∧ delight human ∧ universal human ∧ free human)
    (b : particular beast ∧ delight beast)
    (limit : ¬ universal beast) :
    perfected human ∧ inBroadSense beast ∧ ¬ perfected beast ∧ ¬ (∀ x, inBroadSense x → perfected x) := by
  have full := (higher human).mpr ⟨(broad _).mpr ⟨h.1,h.2.1⟩,h.2.2⟩
  have less := (broad beast).mpr b
  have no : ¬ perfected beast := fun hx => limit ((higher _).mp hx).2.1
  exact ⟨full,less,no,fun hx => no (hx _ less)⟩

/-- I–II.11.2 arg. 2 and ad 2. The reach of an animal’s appetite is evaluated at the particular good it treats as a terminus. The argument claiming it cannot enjoy anything quantifies instead over absolutely final goods. -/
theorem what_counts_as_last_for_an_animal_can_differ_from_the_absolutely_last_end {Good : Type}
    (food highest : Good)
    (takenAsLast absolutelyLast pleases : Good → Prop)
    (appears : takenAsLast food)
    (pleasant : pleases food)
    (limited : ¬ absolutelyLast food)
    (ultimate : absolutelyLast highest) :
    food ≠ highest ∧ (∃ g, takenAsLast g ∧ pleases g ∧ ¬ absolutelyLast g) ∧ ¬ (∀ g, takenAsLast g → absolutelyLast g) := by
  exact ⟨fun h => limited (h ▸ ultimate),⟨_,appears,pleasant,limited⟩,fun h => limited (h _ appears)⟩

/-- I–II.11.3 s.c. and co. The bitter drink, a pleasant stage, and the absolutely final good distinguish mere use, qualified rest and full rest. The intermediate stage supplies a direct comparison with Lombard I.1. -/
theorem a_pleasant_subordinate_end_and_a_bitter_instrument_fail_proper_final_enjoyment_for_different_reasons {Good : Type}
    (drink stage endGood : Good)
    (sweet quiets properlyEnjoyed : Good → Prop)
    (referred : Good → Good → Prop)
    (bitter : ¬ sweet drink)
    (pleasure : sweet stage)
    (onward : referred stage endGood)
    (distinct : endGood ≠ stage)
    (rest : ∀ g, properlyEnjoyed g → quiets g)
    (joy : ∀ g, quiets g → sweet g)
    (terminal : ∀ a b, properlyEnjoyed a → referred a b → b = a)
    (goal : properlyEnjoyed endGood) :
    (¬ properlyEnjoyed drink ∧ ¬ properlyEnjoyed stage) ∧ sweet stage ∧ properlyEnjoyed endGood ∧ drink ≠ stage ∧ ¬ (∀ g, sweet g → properlyEnjoyed g) := by
  have noDrink := Aquinas.MoralFruition.bitter_medicine_is_no_fruit sweet quiets properlyEnjoyed drink bitter rest joy
  obtain ⟨liked,noStage⟩ := Lombard.pleasant_means_can_lack_proper_enjoyment stage endGood sweet properlyEnjoyed referred pleasure onward distinct terminal
  exact ⟨⟨noDrink,noStage⟩,liked,goal,fun h => bitter (h ▸ liked),fun h => noStage (h _ liked)⟩

/-- I–II.11.3 arg. 1 and ad 1. The modifier in the Lord supplies the further terminus. The brother is loved and gives delight. Applying the criterion of final rest rules out reading him as the ultimate terminus. -/
theorem pauls_delight_in_a_brother_can_terminate_in_the_lord {Subject : Type}
    (brother lord : Subject)
    (delights rests : Subject → Prop)
    (referred : Subject → Subject → Prop)
    (glad : delights brother)
    (inTheLord : referred brother lord)
    (different : lord ≠ brother)
    (terminus : ∀ a b, rests a → referred a b → b = a)
    (endOfLove : rests lord) :
    delights brother ∧ ¬ rests brother ∧ rests lord ∧ ¬ (∀ x, delights x → rests x) := by
  obtain ⟨joy,no⟩ := Lombard.pleasant_means_can_lack_proper_enjoyment brother lord delights rests referred glad inTheLord different terminus
  exact ⟨joy,no,endOfLove,fun h => no (h _ joy)⟩

/-- I–II.11.3 arg. 2 and ad 2. Galatians names an effect of the Spirit. In the Ambrosian reading the virtue also has intrinsic desirability, consistent with its further order to beatitude. Lombard registers the same inherited argument. -/
theorem the_fruit_of_the_spirit_can_be_loved_intrinsically_and_still_be_ordered_to_beatitude {Good : Type}
    (virtue happiness : Good)
    (produced fruit sought loved rests : Good → Prop)
    (referred : Good → Good → Prop)
    (effect : produced virtue)
    (pauline : ∀ g, produced g → fruit g)
    (ambrose : ∀ g, fruit g → sought g)
    (love : ∀ g, sought g → loved g)
    (beyond : referred virtue happiness)
    (unequal : happiness ≠ virtue)
    (finality : ∀ a b, rests a → referred a b → b = a) :
    fruit virtue ∧ loved virtue ∧ ¬ rests virtue ∧ ¬ (∀ x, fruit x → rests x) := by
  have named := pauline _ effect
  have joy := Lombard.ambrosian_fruit_argument_reaches_intrinsic_love virtue fruit sought loved named ambrose love
  have no : ¬ rests virtue := fun h => unequal (finality _ _ h beyond)
  exact ⟨named,joy,no,fun h => no (h _ named)⟩

/-- I–II.11.3 arg. 3 and ad 3. Distinct presentations of the end as object and as attained can refer to one good. The reflexivity of willing gives no inference to a second ultimate referent. -/
theorem reflecting_on_enjoyment_need_not_introduce_a_second_ultimate_end {Good Presentation : Type}
    (asObject asAttained : Presentation)
    (god : Good)
    (referent : Presentation → Good)
    (attainment : Presentation → Prop)
    (object : referent asObject = god)
    (application : referent asAttained = referent asObject)
    (realization : attainment asAttained)
    (distinction : ¬ attainment asObject) :
    asObject ≠ asAttained ∧ referent asAttained = god ∧ ¬ (∀ p q, referent p = referent q → p = q) := by
  refine ⟨fun eq => distinction (eq ▸ realization),application.trans object,?_⟩
  intro unique
  exact distinction ((unique _ _ application) ▸ realization)

/-- I–II.11.4 arg. 1, s.c., co., ad 1 and ad 3. Complete enjoyment requires real possession. Loving the end for its own sake can give proper, imperfect enjoyment in hope. This conjunction is precisely what the universalizing objection excludes. -/
theorem an_end_held_in_intention_can_support_proper_enjoyment_before_actual_attainment {Good : Type}
    (g : Good)
    (held possessed anticipates complete proper : Good → Prop)
    (endInView : held g)
    (awaited : ¬ possessed g)
    (hope : ∀ x, held x → ¬ possessed x → anticipates x)
    (full : ∀ x, complete x → possessed x)
    (specificationByEnd : ∀ x, held x → anticipates x → proper x) :
    proper g ∧ anticipates g ∧ ¬ complete g ∧ ¬ (∀ x, proper x → possessed x) := by
  obtain ⟨partialJoy,no⟩ := Aquinas.MoralFruition.intended_and_possessed_fruit held possessed anticipates complete g endInView awaited hope full
  have yes := specificationByEnd _ endInView partialJoy
  exact ⟨yes, partialJoy, no, fun h => awaited (h _ yes)⟩

/-- I–II.11.4 arg. 2 and ad 2. Compare enjoyment of an intermediate pleasant object already obtained with enjoyment of the final object still awaited. The first fails on the side of the object, the second on the side of the agent’s mode of possession. -/
theorem defect_in_the_object_and_defect_in_possession_have_independent_tests {Good : Type}
    (middle finalGood : Good)
    (takenAsLast has delights : Good → Prop)
    (part : ¬ takenAsLast middle)
    (present : has middle)
    (pleasing : delights middle)
    (endOfLove : takenAsLast finalGood)
    (absent : ¬ has finalGood)
    (hope : delights finalGood) :
    (∃ g, delights g ∧ has g ∧ ¬ takenAsLast g) ∧ (∃ g, delights g ∧ takenAsLast g ∧ ¬ has g) ∧ ¬ (∀ g, delights g → (has g ↔ takenAsLast g)) := by
  exact ⟨⟨_,pleasing,present,part⟩,⟨_,hope,endOfLove,absent⟩,fun h => part ((h _ pleasing).mp present)⟩

/-- I–II.11.3 ad 1 and Lombard I.1 c.3 §5. Both authors cite Augustine’s reading of Philemon. In their shared interpretation the end of love differs from the brother. Removing the qualification leaves open a rival interpretation of the same affectionate words. -/
theorem the_qualification_in_the_lord_identifies_the_end_of_love_while_preserving_love_for_the_brother {Good : Type}
    (brother lord : Good)
    (loved : Good → Prop)
    (qualified bare : Good → Good)
    (affection : loved brother)
    (phrased : qualified brother = lord)
    (different : lord ≠ brother)
    (rival : bare brother = brother) :
    loved brother ∧ qualified brother ≠ brother ∧ qualified ≠ bare ∧ ¬ (∀ reading : Good → Good, loved brother → reading brother ≠ brother) := by
  obtain ⟨love,other⟩ := Lombard.loving_a_neighbor_in_god brother lord loved qualified affection phrased different
  exact ⟨love,other,fun h => other ((congrFun h brother).trans rival),fun h => h bare love rival⟩

/-- I–II.11.4 ad 1–2, read beside Lombard I.1 c.3. Love and hope supply a person who actually rejoices in the object while still awaiting full sight. Conflating this joy with full possession would contradict the premises. -/
theorem the_pilgrims_real_delight_in_the_object_can_coexist_with_desire_for_its_future_full_possession {Person : Type}
    (pilgrim : Person)
    (adheres enjoys sees fullyEnjoys hopes : Person → Prop)
    (love : adheres pilgrim)
    (expectation : hopes pilgrim)
    (unseen : ¬ sees pilgrim)
    (present : ∀ p, adheres p → enjoys p)
    (vision : ∀ p, fullyEnjoys p → sees p) :
    (∃ p, hopes p ∧ enjoys p ∧ ¬ fullyEnjoys p) ∧ ¬ (∀ p, enjoys p → sees p) := by
  obtain ⟨joy,unfulfilled⟩ := Lombard.pilgrim_enjoyment_without_the_fullness_of_vision pilgrim adheres enjoys sees fullyEnjoys love unseen present vision
  exact ⟨⟨_,expectation,joy,unfulfilled⟩,fun h => unseen (h _ joy)⟩

end Aquinas.EnjoymentAndItsEnd
