theory The_Breadth_Of_The_Heart_And_The_Thirst_Of_Wisdom
  imports Moral_Delight_Effects Lombard_Ends_Of_Love_Arguments
begin

lemma recognizing_attainment_and_welcoming_it_can_enlarge_affection_with_bodily_width_fixed:
  fixes glad recognizes welcomes inwardGood inwardWelcome :: "'p \<Rightarrow> bool"
    and widthBefore widthAfter :: "'p \<Rightarrow> nat"
  assumes fixed: "widthBefore p = widthAfter p"
    and twoPowers: "\<forall>x. glad x \<longrightarrow> recognizes x \<and> welcomes x"
    and knowledge: "\<forall>x. recognizes x \<longrightarrow> inwardGood x"
    and reception: "\<forall>x. welcomes x \<longrightarrow> inwardWelcome x" and joy: "glad p"
  shows "(inwardGood p \<and> inwardWelcome p) \<and> \<not> (widthBefore p < widthAfter p)"
proof
  show "inwardGood p \<and> inwardWelcome p" by (rule enlargement_of_heart_by_attainment[OF twoPowers knowledge reception joy])
  show "\<not> (widthBefore p < widthAfter p)" using fixed by simp
qed

lemma pauls_outward_care_and_isaiahs_inward_welcome_can_both_be_called_breadth:
  assumes "cares p q" "receives p" "\<And>x y. cares x y \<Longrightarrow> broad x" "\<And>x. receives x \<Longrightarrow> broad x"
  shows "((cares p q \<longrightarrow> broad p) \<and> (receives p \<longrightarrow> broad p)) \<and> (broad p \<and> cares p q \<and> receives p) \<and>
    \<not> (\<forall>x y. cares x y \<longrightarrow> \<not> receives x)"
  using assms by blast

lemma an_instance_in_isaiah_witnesses_the_image_without_making_its_every_use_univocal:
  assumes "broad isaiah \<and> signifiesJoy isaiah" "broad psalm \<and> signifiesLove psalm" "\<not> signifiesJoy psalm"
  shows "(\<exists>u. broad u \<and> signifiesJoy u) \<and> (\<exists>u. broad u \<and> signifiesLove u) \<and> \<not> (\<forall>u. broad u \<longrightarrow> signifiesJoy u)"
  using assms by blast

lemma affective_openness_can_begin_in_desire_and_increase_at_possession:
  "\<exists>(has::bool \<Rightarrow> bool) (capacity::bool \<Rightarrow> nat).
    (\<not> has False \<and> 0 < capacity False) \<and> (has True \<and> capacity False < capacity True) \<and>
    \<not> (\<forall>t. 0 < capacity t \<longrightarrow> \<not> has t)"
  by (rule exI[of _ id], rule exI[of _ "\<lambda>t. if t then 2 else 1"]) (simp add: all_bool_eq ex_bool_eq)

lemma holding_the_good_fast_can_coexist_with_openness_in_the_one_who_holds_it:
  assumes "enjoys p g" "\<And>x y. enjoys x y \<Longrightarrow> retains x y" "\<And>x y. enjoys x y \<Longrightarrow> openHeart x"
  shows "(retains p g \<and> openHeart p) \<and> \<not> (\<forall>x y. retains x y \<longrightarrow> \<not> openHeart x)"
  using assms by blast

lemma pleasure_in_a_verse_can_occasion_a_desire_for_what_is_still_unheard:
  fixes enjoys has wants :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and completes :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes joy: "enjoys p first" and heard: "has p first" and sequence: "completes rest first"
    and unheard: "\<not> has p rest" and anticipation: "\<forall>x g h. enjoys x g \<longrightarrow> completes h g \<longrightarrow> \<not> has x h \<longrightarrow> wants x h"
  shows "first \<noteq> rest \<and> enjoys p first \<and> wants p rest"
proof -
  have both: "enjoys p first \<and> wants p rest"
    by (rule pleasure_in_a_part_can_prompt_desire_for_the_rest[where p=p and first=first and rest=rest and enjoys=enjoys and has=has and wants=wants and completes=completes, OF joy sequence unheard anticipation])
  from both heard unheard show ?thesis by auto
qed

lemma present_enjoyment_of_a_perfect_good_can_awaken_desire_for_a_fullness_the_pilgrim_lacks:
  fixes adheres enjoys sees fullyEnjoys longs :: "'p \<Rightarrow> bool"
  assumes love: "adheres p" and noVision: "\<not> sees p" and present: "\<forall>x. adheres x \<longrightarrow> enjoys x"
    and full: "\<forall>x. fullyEnjoys x \<longrightarrow> sees x" and draw: "\<And>x. enjoys x \<Longrightarrow> \<not> fullyEnjoys x \<Longrightarrow> longs x"
    and perfection: "objectPerfect"
  shows "objectPerfect \<and> enjoys p \<and> \<not> fullyEnjoys p \<and> longs p"
proof -
  have now: "enjoys p \<and> \<not> fullyEnjoys p" by (rule pilgrim_enjoyment_without_the_fullness_of_vision[where pilgrim=p and adheres=adheres and enjoys=enjoys and sees=sees and fullyEnjoys=fullyEnjoys, OF love noVision present full])
  with draw perfection show ?thesis by blast
qed

lemma an_imperfect_object_does_not_supply_the_printed_premise_about_perfection_in_itself:
  "\<exists>(objectPerfect::bool \<Rightarrow> bool) whollyReceived partiallyReceived.
    (objectPerfect True \<and> partiallyReceived True \<and> \<not> whollyReceived True) \<and>
    (\<not> objectPerfect False \<and> partiallyReceived False \<and> \<not> whollyReceived False) \<and>
    \<not> (\<forall>g. partiallyReceived g \<longrightarrow> \<not> whollyReceived g \<longrightarrow> objectPerfect g)"
  by (rule exI[of _ id], rule exI[of _ "\<lambda>_. False"], rule exI[of _ "\<lambda>_. True"]) (simp add: all_bool_eq ex_bool_eq)

lemma augustines_reading_of_the_well_supplies_a_bodily_witness_to_renewed_thirst:
  assumes "drinks p" "\<And>x. drinks x \<Longrightarrow> renews x" "\<And>x. drinks x \<Longrightarrow> bodily x"
  shows "(\<exists>x. bodily x \<and> renews x) \<and> (\<exists>(enjoys::bool \<Rightarrow> bool) thirsts.
    (enjoys True \<and> thirsts True) \<and> (enjoys False \<and> \<not> thirsts False))"
proof
  show "\<exists>x. bodily x \<and> renews x" using assms by blast
  show "\<exists>(enjoys::bool \<Rightarrow> bool) thirsts. (enjoys True \<and> thirsts True) \<and> (enjoys False \<and> \<not> thirsts False)"
    by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id]) simp
qed

lemma unfailing_relish_in_what_an_angel_possesses_can_survive_the_cessation_of_desire_from_lack:
  assumes "possesses p" "\<And>x. possesses x \<Longrightarrow> \<not> lacks x" "\<And>x. thirstFromLack x \<Longrightarrow> lacks x" "\<not> wearies p"
  shows "(possesses p \<and> \<not> wearies p \<and> \<not> thirstFromLack p) \<and> \<not> (\<forall>x. \<not> wearies x \<longrightarrow> thirstFromLack x)"
  using assms by blast

lemma remembering_the_same_pleasant_food_can_whet_appetite_or_excite_aversion:
  "\<exists>(remembers::bool \<Rightarrow> bool) hungry desires averse.
    (remembers True \<and> hungry True \<and> desires True \<and> \<not> averse True) \<and>
    (remembers False \<and> \<not> hungry False \<and> \<not> desires False \<and> averse False) \<and>
    \<not> (\<forall>p. remembers p \<longrightarrow> desires p)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ id], rule exI[of _ id], rule exI[of _ Not]) (simp add: all_bool_eq ex_bool_eq)

lemma fatigue_of_a_supporting_power_can_halt_contemplation_without_satiety_with_its_object:
  assumes "tired p" "\<And>x. tired x \<Longrightarrow> \<not> continues x" "relishes p"
  shows "\<not> continues p \<and> relishes p \<and> \<not> (\<forall>x. \<not> continues x \<longrightarrow> \<not> relishes x)"
  using assms by blast

lemma a_longing_to_look_into_the_proclaimed_things_alone_does_not_identify_its_object_as_a_person:
  "\<exists>(reports::bool \<Rightarrow> bool) (gazes::bool \<Rightarrow> bool \<Rightarrow> bool) angel things person.
    things \<noteq> person \<and> reports things \<and> gazes angel things \<and> \<not> gazes angel person \<and>
    \<not> (\<forall>x. reports x \<longrightarrow> gazes angel x \<longrightarrow> gazes angel person)"
  by (rule exI[of _ Not], rule exI[of _ "\<lambda>_ x. \<not> x"], rule exI[of _ True],
      rule exI[of _ False], rule exI[of _ True]) (simp add: all_bool_eq ex_bool_eq)

end
