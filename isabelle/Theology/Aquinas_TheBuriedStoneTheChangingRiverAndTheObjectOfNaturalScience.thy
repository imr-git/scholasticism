theory Aquinas_TheBuriedStoneTheChangingRiverAndTheObjectOfNaturalScience
  imports Aquinas_OneRationalWillForAnEndAndForTheMeansOfAttainingIt
begin

lemma augustines_unseen_stone_tests_the_claim_that_a_real_body_must_appear_to_a_bodily_sense:
  fixes stone :: "'object"
    and genuine :: "'object \<Rightarrow> bool"
    and sees couldSee :: "'person \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "genuine stone \<and> (\<forall> p. \<not> sees p stone)"
  shows "(\<exists> x. genuine x \<and> (\<forall> p. \<not> sees p x)) \<and> \<not> (\<forall> x. genuine x \<longrightarrow> (\<exists> p. sees p x))"
  proof -
  note h = a_genuine_buried_stone_refutes_actual_observation_as_a_condition_of_genuineness[where stone=stone and genuine=genuine and sees=sees and couldSee=couldSee, OF assms]
  show ?thesis using h assms by blast
qed

lemma distinguishing_the_act_of_grasping_love_from_picturing_ones_neighbour_does_not_restrict_every_intelligible_object_to_a_picture:
  fixes letters neighbour love :: "'object"
    and visible pictured understood :: "'object \<Rightarrow> bool"
  assumes "visible letters"
    "\<not> visible neighbour \<and> pictured neighbour"
    "understood love \<and> \<not> pictured love"
  shows "(letters \<noteq> neighbour \<and> neighbour \<noteq> love) \<and> (\<exists> x. understood x \<and> \<not> pictured x) \<and> \<not> (\<forall> x. pictured x \<longrightarrow> visible x)"
  proof -
  note h = the_letters_the_imagined_neighbour_and_the_love_grasped_in_one_command_are_three_distinct_objects_of_attention[where letters=letters and neighbour=neighbour and love=love and presentToEye=visible and pictured=pictured and understood=understood, OF assms]
  show ?thesis using h assms by blast
qed

lemma failure_of_sense_to_reach_a_spiritual_object_does_not_make_the_scope_of_intellect_symmetrically_exclusive:
  fixes body good :: "'object"
    and senses understands :: "'object \<Rightarrow> bool"
  assumes "senses body"
    "\<forall> x. senses x \<longrightarrow> understands x"
    "understands good \<and> \<not> senses good"
  shows "(senses body \<and> understands body) \<and> \<not> (\<forall> x. understands x \<longrightarrow> senses x) \<and> \<not> (\<forall> x. senses x \<longrightarrow> \<not> understands x)"
  using assms by blast

lemma variation_in_the_position_of_a_body_does_not_entail_variation_in_every_predicate_under_which_it_is_known:
  fixes early late :: "'time"
    and position :: "'time \<Rightarrow> 'place"
    and kindOf :: "'time \<Rightarrow> 'classification"
  assumes "position early \<noteq> position late"
    "kindOf early = kindOf late"
  shows "early \<noteq> late \<and> \<not> (\<forall> x y. position x \<noteq> position y \<longrightarrow> kindOf x \<noteq> kindOf y)"
  using assms by blast

lemma the_existence_of_natural_science_entails_that_at_least_one_intellectual_act_reaches_a_movable_body:
  fixes specimen :: "'body"
    and mobile knownByScience knownIntellectually :: "'body \<Rightarrow> bool"
  assumes "mobile specimen \<and> knownByScience specimen"
    "\<forall> x. knownByScience x \<longrightarrow> knownIntellectually x"
  shows "(\<exists> x. mobile x \<and> knownIntellectually x) \<and> \<not> (\<forall> x. mobile x \<longrightarrow> \<not> knownIntellectually x)"
  using assms by blast

lemma successive_contacts_can_involve_different_water_while_remaining_contacts_with_one_river:
  fixes earlier later :: "'contact"
    and portion :: "'contact \<Rightarrow> 'water"
    and channel :: "'contact \<Rightarrow> 'river"
  assumes "portion earlier \<noteq> portion later"
    "channel earlier = channel later"
  shows "(earlier \<noteq> later \<and> channel earlier = channel later) \<and> \<not> (\<forall> x y. channel x = channel y \<longrightarrow> portion x = portion y)"
  using assms by blast

lemma a_science_confined_to_separate_unchanging_forms_would_omit_the_material_and_moving_causes_of_a_physical_change:
  fixes bronze maker :: "'cause"
    and material moving separate known :: "'cause \<Rightarrow> bool"
  assumes "material bronze \<and> moving maker"
    "known bronze \<and> known maker"
    "\<forall> x. separate x \<longrightarrow> \<not> material x \<and> \<not> moving x"
  shows "(known bronze \<and> \<not> separate bronze) \<and> (known maker \<and> \<not> separate maker) \<and> \<not> (\<forall> x. known x \<longrightarrow> separate x)"
  using assms by blast

lemma unchanged_information_about_a_separate_form_cannot_determine_a_difference_between_two_sensible_states_without_an_additional_connection:
  fixes here elsewhere :: "'world"
    and information :: "'world \<Rightarrow> 'form"
    and physical :: "'world \<Rightarrow> 'fact"
  assumes "information here = information elsewhere"
    "physical here \<noteq> physical elsewhere"
  shows "\<not> (\<exists> explain. \<forall> x. explain (information x) = physical x)"
  using assms by metis

lemma the_same_coloured_appearance_can_be_received_without_the_gold_and_whiteness_without_the_sweetness:
  fixes sweetWhite plainWhite gold eye :: "'subject"
    and white sweet goldenColour goldMatter :: "'subject \<Rightarrow> bool"
  assumes "white sweetWhite \<and> white plainWhite"
    "sweet sweetWhite \<and> \<not> sweet plainWhite"
    "goldenColour gold \<and> goldenColour eye"
    "goldMatter gold \<and> \<not> goldMatter eye"
  shows "(sweetWhite \<noteq> plainWhite \<and> \<not> (\<forall> x. white x \<longrightarrow> sweet x)) \<and> (gold \<noteq> eye \<and> \<not> (\<forall> x. goldenColour x \<longrightarrow> goldMatter x))"
  using assms by blast

lemma a_bodily_thing_known_and_an_immaterial_mode_of_reception_can_be_affirmed_together:
  fixes body mind :: "'subject"
    and likeness :: "'form"
    and bodily immaterial :: "'subject \<Rightarrow> bool"
    and receives intellectualReception :: "'subject \<Rightarrow> 'form \<Rightarrow> bool"
    and knownThrough :: "'subject \<Rightarrow> 'form \<Rightarrow> bool"
  assumes "bodily body \<and> knownThrough body likeness"
    "receives mind likeness"
    "immaterial mind"
    "\<forall> r f. immaterial r \<longrightarrow> receives r f \<longrightarrow> intellectualReception r f"
  shows "(bodily body \<and> knownThrough body likeness \<and> intellectualReception mind likeness) \<and> \<not> (\<forall> x f. bodily x \<longrightarrow> knownThrough x f \<longrightarrow> \<not> intellectualReception mind f)"
  proof -
  note h = the_mode_of_a_known_form_follows_its_recipient[where body=body and intellect=mind and form=likeness and bodily=bodily and immaterial=immaterial and received=receives and immaterialReception=intellectualReception, OF conjunct1[OF assms(1)] assms(2-4)]
  show ?thesis using assms h by blast
qed

lemma the_immaterial_form_present_to_the_intellect_can_be_the_means_for_knowing_a_body_that_is_not_itself_in_the_intellect:
  fixes body species :: "'object"
    and presentInMind known :: "'object \<Rightarrow> bool"
    and representedBy :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "representedBy body species"
    "presentInMind species \<and> \<not> presentInMind body"
    "\<forall> x f. representedBy x f \<longrightarrow> presentInMind f \<longrightarrow> known x"
  shows "(known body \<and> body \<noteq> species) \<and> \<not> (\<forall> x. known x \<longrightarrow> presentInMind x)"
  using assms by blast

lemma god_and_the_prophet_in_augustines_examples_refute_the_claim_that_every_known_bodily_event_must_be_seen_by_the_knowers_eyes:
  fixes god prophet :: "'knower"
    and gift :: "'event"
    and physical :: "'event \<Rightarrow> bool"
    and knows seesWithEyes :: "'knower \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "physical gift"
    "knows god gift \<and> \<not> seesWithEyes god gift"
    "knows prophet gift \<and> \<not> seesWithEyes prophet gift"
  shows "(\<exists> p. knows p gift \<and> \<not> seesWithEyes p gift) \<and> \<not> (\<forall> p e. physical e \<longrightarrow> knows p e \<longrightarrow> seesWithEyes p e) \<and> knows god gift"
  using assms by blast

lemma a_change_of_quality_can_preserve_the_substance_and_a_change_of_substantial_form_can_preserve_its_material_subject:
  fixes alteration generation :: "'case"
    and changedQuality changedForm sameSubstance sameMatter :: "'case \<Rightarrow> bool"
  assumes "changedQuality alteration \<and> sameSubstance alteration"
    "changedForm generation \<and> sameMatter generation"
    "\<forall> x. changedForm x \<longrightarrow> \<not> sameSubstance x"
  shows "(sameSubstance alteration \<and> \<not> sameSubstance generation) \<and> (changedForm generation \<and> sameMatter generation) \<and> alteration \<noteq> generation"
  using assms by blast

lemma socrates_can_cease_to_sit_while_the_entailment_from_sitting_to_remaining_in_place_holds_at_every_time:
  fixes seated risen :: "'moment"
    and sits staysAtPlace :: "'moment \<Rightarrow> bool"
  assumes "sits seated"
    "\<not> sits risen"
    "\<forall> t. sits t \<longrightarrow> staysAtPlace t"
  shows "(staysAtPlace seated \<and> \<not> (\<forall> t. sits t)) \<and> (\<forall> t. sits t \<longrightarrow> staysAtPlace t) \<and> seated \<noteq> risen"
  proof -
  note h = a_contingent_run_can_have_a_necessary_consequence[where now=seated and thenState=risen and running=sits and moving=staysAtPlace, OF assms]
  show ?thesis using h assms by blast
qed

end
