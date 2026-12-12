theory Enjoyment_And_Its_End
  imports Lombard_Ends_Of_Love_Arguments Moral_Fruition
begin

lemma intellectual_vision_and_appetitive_enjoyment_can_have_one_object_and_distinct_agents:
  fixes intellect will :: "'power"
    and vision :: "'good"
    and sees welcomes movesTo :: "'power \<Rightarrow> 'good \<Rightarrow> bool"
    and enjoys appetitive :: "'power \<Rightarrow> bool"
    and endGood :: "'good \<Rightarrow> bool"
  assumes intellectual: "sees intellect vision"
    and delighted: "welcomes will vision"
    and movement: "movesTo will vision"
    and distinctTask: "\<not> sees will vision"
    and fruition: "enjoys will"
    and openFruit: "(\<forall> x. enjoys x \<longrightarrow> (\<exists> g. endGood g \<and> welcomes x g))"
    and delight: "(\<forall> x g. endGood g \<longrightarrow> welcomes x g \<longrightarrow> appetitive x)"
  shows "appetitive will \<and> intellect \<noteq> will \<and> (sees intellect vision \<and> movesTo will vision \<and> welcomes will vision) \<and> \<not> ((\<forall> f g. welcomes f g \<longrightarrow> sees f g))"
proof -
  have "appetitive will" by (rule fruition_belongs_to_appetite[where fruition=enjoys and welcomes=welcomes and endGood=endGood, OF openFruit delight fruition])
  with intellectual delighted movement distinctTask show ?thesis by blast
qed

lemma the_ends_of_sight_and_hearing_can_both_fall_within_one_appetites_range:
  fixes sight hearing appetite :: "'power"
    and color sound :: "'good"
    and executes seeks :: "'power \<Rightarrow> 'good \<Rightarrow> bool"
  assumes visible: "executes sight color"
    and audible: "executes hearing sound"
    and separate: "\<not> executes sight sound"
    and common: "(\<forall> f g. executes f g \<longrightarrow> seeks appetite g)"
  shows "sight \<noteq> hearing \<and> color \<noteq> sound \<and> seeks appetite color \<and> seeks appetite sound \<and> \<not> ((\<forall> g. seeks appetite g \<longrightarrow> executes sight g))"
using assms by blast

lemma perception_of_suitability_can_be_held_fixed_while_complacency_varies:
  fixes first second :: "'occasion"
    and perceives pleased delights :: "'occasion \<Rightarrow> bool"
  assumes p: "perceives first"
    and q: "perceives second"
    and rest: "pleased first"
    and lack: "\<not> pleased second"
    and analysisOf: "(\<forall> x. delights x \<longleftrightarrow> perceives x \<and> pleased x)"
  shows "delights first \<and> \<not> delights second \<and> first \<noteq> second \<and> \<not> ((\<forall> x. perceives x \<longrightarrow> delights x))"
using assms by blast

lemma reaching_an_end_without_cognition_and_enjoying_food_supply_different_cases:
  fixes stone beast :: "'subject"
    and executes enjoys commands knows :: "'subject \<Rightarrow> bool"
  assumes motion: "executes stone"
    and blind: "\<not> knows stone"
    and food: "enjoys beast"
    and appetite: "(\<forall> x. enjoys x \<longrightarrow> commands x)"
    and knowledge: "(\<forall> x. commands x \<longrightarrow> knows x)"
  shows "executes stone \<and> \<not> enjoys stone \<and> knows beast \<and> stone \<noteq> beast \<and> \<not> ((\<forall> s. executes s \<longrightarrow> enjoys s))"
proof -
  have h: "executes stone \<and> \<not> enjoys stone" by (rule execution_alone_does_not_amount_to_fruition[where executes=executes and stone=stone and enjoys=enjoys and commands=commands and knows=knows, OF motion blind appetite knowledge])
  with food appetite knowledge show ?thesis by blast
qed

lemma perfect_and_imperfect_enjoyment_reconcile_the_two_augustinian_witnesses:
  fixes human beast :: "'subject"
    and particular universal free delight :: "'subject \<Rightarrow> bool"
    and inBroadSense perfected :: "'subject \<Rightarrow> bool"
  assumes broad: "(\<forall> x. inBroadSense x \<longleftrightarrow> particular x \<and> delight x)"
    and higher: "(\<forall> x. perfected x \<longleftrightarrow> inBroadSense x \<and> universal x \<and> free x)"
    and h: "particular human \<and> delight human \<and> universal human \<and> free human"
    and b: "particular beast \<and> delight beast"
    and limit: "\<not> universal beast"
  shows "perfected human \<and> inBroadSense beast \<and> \<not> perfected beast \<and> \<not> ((\<forall> x. inBroadSense x \<longrightarrow> perfected x))"
using assms by blast

lemma what_counts_as_last_for_an_animal_can_differ_from_the_absolutely_last_end:
  fixes food highest :: "'good"
    and takenAsLast absolutelyLast pleases :: "'good \<Rightarrow> bool"
  assumes appears: "takenAsLast food"
    and pleasant: "pleases food"
    and limited: "\<not> absolutelyLast food"
    and ultimate: "absolutelyLast highest"
  shows "food \<noteq> highest \<and> ((\<exists> g. takenAsLast g \<and> pleases g \<and> \<not> absolutelyLast g)) \<and> \<not> ((\<forall> g. takenAsLast g \<longrightarrow> absolutelyLast g))"
using assms by blast

lemma a_pleasant_subordinate_end_and_a_bitter_instrument_fail_proper_final_enjoyment_for_different_reasons:
  fixes drink stage endGood :: "'good"
    and sweet quiets properlyEnjoyed :: "'good \<Rightarrow> bool"
    and referred :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes bitter: "\<not> sweet drink"
    and pleasure: "sweet stage"
    and onward: "referred stage endGood"
    and distinct: "endGood \<noteq> stage"
    and rest: "(\<forall> g. properlyEnjoyed g \<longrightarrow> quiets g)"
    and joy: "(\<forall> g. quiets g \<longrightarrow> sweet g)"
    and terminal: "(\<forall> a b. properlyEnjoyed a \<longrightarrow> referred a b \<longrightarrow> b = a)"
    and goal: "properlyEnjoyed endGood"
  shows "(\<not> properlyEnjoyed drink \<and> \<not> properlyEnjoyed stage) \<and> sweet stage \<and> properlyEnjoyed endGood \<and> drink \<noteq> stage \<and> \<not> ((\<forall> g. sweet g \<longrightarrow> properlyEnjoyed g))"
proof -
  have noDrink: "\<not> properlyEnjoyed drink" by (rule bitter_medicine_is_no_fruit[where sweet=sweet and quiets=quiets and properlyEnjoyed=properlyEnjoyed and bitterMedicine=drink, OF bitter rest joy])
  have stage: "sweet stage \<and> \<not> properlyEnjoyed stage" by (rule pleasant_means_can_lack_proper_enjoyment[where means=stage and finalGood=endGood and referred=referred and delights=sweet and properlyEnjoys=properlyEnjoyed, OF pleasure onward distinct terminal])
  with noDrink goal bitter show ?thesis by blast
qed

lemma pauls_delight_in_a_brother_can_terminate_in_the_lord:
  fixes brother lord :: "'subject"
    and delights rests :: "'subject \<Rightarrow> bool"
    and referred :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes glad: "delights brother"
    and inTheLord: "referred brother lord"
    and different: "lord \<noteq> brother"
    and terminus: "(\<forall> a b. rests a \<longrightarrow> referred a b \<longrightarrow> b = a)"
    and endOfLove: "rests lord"
  shows "delights brother \<and> \<not> rests brother \<and> rests lord \<and> \<not> ((\<forall> x. delights x \<longrightarrow> rests x))"
proof -
  have h: "delights brother \<and> \<not> rests brother" by (rule pleasant_means_can_lack_proper_enjoyment[where means=brother and finalGood=lord and referred=referred and delights=delights and properlyEnjoys=rests, OF glad inTheLord different terminus])
  with endOfLove show ?thesis by blast
qed

lemma the_fruit_of_the_spirit_can_be_loved_intrinsically_and_still_be_ordered_to_beatitude:
  fixes virtue happiness :: "'good"
    and produced fruit sought loved rests :: "'good \<Rightarrow> bool"
    and referred :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes effect: "produced virtue"
    and pauline: "(\<forall> g. produced g \<longrightarrow> fruit g)"
    and ambrose: "(\<forall> g. fruit g \<longrightarrow> sought g)"
    and love: "(\<forall> g. sought g \<longrightarrow> loved g)"
    and beyond: "referred virtue happiness"
    and unequal: "happiness \<noteq> virtue"
    and finality: "(\<forall> a b. rests a \<longrightarrow> referred a b \<longrightarrow> b = a)"
  shows "fruit virtue \<and> loved virtue \<and> \<not> rests virtue \<and> \<not> ((\<forall> x. fruit x \<longrightarrow> rests x))"
proof -
  have named: "fruit virtue" using effect pauline by blast
  have "loved virtue" by (rule ambrosian_fruit_argument_reaches_intrinsic_love[where virtue=virtue and fruit=fruit and soughtForItself=sought and lovedForItself=loved, OF named ambrose love])
  with named beyond unequal finality show ?thesis by blast
qed

lemma reflecting_on_enjoyment_need_not_introduce_a_second_ultimate_end:
  fixes asObject asAttained :: "'presentation"
    and god :: "'good"
    and referent :: "'presentation \<Rightarrow> 'good"
    and attainment :: "'presentation \<Rightarrow> bool"
  assumes object: "referent asObject = god"
    and application: "referent asAttained = referent asObject"
    and realization: "attainment asAttained"
    and distinction: "\<not> attainment asObject"
  shows "asObject \<noteq> asAttained \<and> referent asAttained = god \<and> \<not> ((\<forall> p q. referent p = referent q \<longrightarrow> p = q))"
using assms by metis

lemma an_end_held_in_intention_can_support_proper_enjoyment_before_actual_attainment:
  fixes g :: "'good"
    and held possessed anticipates complete proper :: "'good \<Rightarrow> bool"
  assumes endInView: "held g"
    and awaited: "\<not> possessed g"
    and hope: "(\<forall> x. held x \<longrightarrow> \<not> possessed x \<longrightarrow> anticipates x)"
    and full: "(\<forall> x. complete x \<longrightarrow> possessed x)"
    and specificationByEnd: "(\<forall> x. held x \<longrightarrow> anticipates x \<longrightarrow> proper x)"
  shows "proper g \<and> anticipates g \<and> \<not> complete g \<and> \<not> ((\<forall> x. proper x \<longrightarrow> possessed x))"
proof -
  have h: "anticipates g \<and> \<not> complete g" by (rule intended_and_possessed_fruit[where g=g and heldAsLastInIntention=held and possessed=possessed and anticipatory=anticipates and complete=complete, OF endInView awaited hope full])
  with specificationByEnd endInView awaited show ?thesis by blast
qed

lemma defect_in_the_object_and_defect_in_possession_have_independent_tests:
  fixes middle finalGood :: "'good"
    and takenAsLast has delights :: "'good \<Rightarrow> bool"
  assumes part: "\<not> takenAsLast middle"
    and present: "has middle"
    and pleasing: "delights middle"
    and endOfLove: "takenAsLast finalGood"
    and absent: "\<not> has finalGood"
    and hope: "delights finalGood"
  shows "((\<exists> g. delights g \<and> has g \<and> \<not> takenAsLast g)) \<and> ((\<exists> g. delights g \<and> takenAsLast g \<and> \<not> has g)) \<and> \<not> ((\<forall> g. delights g \<longrightarrow> (has g \<longleftrightarrow> takenAsLast g)))"
using assms by blast

lemma the_qualification_in_the_lord_identifies_the_end_of_love_while_preserving_love_for_the_brother:
  fixes brother lord :: "'good"
    and loved :: "'good \<Rightarrow> bool"
    and withModifier bare :: "'good \<Rightarrow> 'good"
  assumes affection: "loved brother"
    and phrased: "withModifier brother = lord"
    and different: "lord \<noteq> brother"
    and rival: "bare brother = brother"
  shows "loved brother \<and> withModifier brother \<noteq> brother \<and> withModifier \<noteq> bare \<and> \<not> ((\<forall> reading. loved brother \<longrightarrow> reading brother \<noteq> brother))"
proof -
  have h: "loved brother \<and> withModifier brother \<noteq> brother" by (rule loving_a_neighbor_in_god[where loved=loved and neighbor=brother and god=lord and end_of_love=withModifier, OF affection phrased different])
  from h rival show ?thesis by metis
qed

lemma the_pilgrims_real_delight_in_the_object_can_coexist_with_desire_for_its_future_full_possession:
  fixes pilgrim :: "'person"
    and adheres enjoys sees fullyEnjoys hopes :: "'person \<Rightarrow> bool"
  assumes love: "adheres pilgrim"
    and expectation: "hopes pilgrim"
    and unseen: "\<not> sees pilgrim"
    and present: "(\<forall> p. adheres p \<longrightarrow> enjoys p)"
    and vision: "(\<forall> p. fullyEnjoys p \<longrightarrow> sees p)"
  shows "((\<exists> p. hopes p \<and> enjoys p \<and> \<not> fullyEnjoys p)) \<and> \<not> ((\<forall> p. enjoys p \<longrightarrow> sees p))"
proof -
  have h: "enjoys pilgrim \<and> \<not> fullyEnjoys pilgrim" by (rule pilgrim_enjoyment_without_the_fullness_of_vision[where pilgrim=pilgrim and adheres=adheres and enjoys=enjoys and sees=sees and fullyEnjoys=fullyEnjoys, OF love unseen present vision])
  from h expectation unseen show ?thesis by blast
qed

end
