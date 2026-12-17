theory Aquinas_StoredImpressionsTheDreamerAndTheInterpreter
  imports Aquinas_TheHeardWordTheOccasionOfPassionAndTheDirectionOfConsent Warnings_About_Temptation_And_The_Judgment_Of_An_Appearance The_Mirror_The_Dreamer_The_Interpreter_And_The_Saying_Of_Caiaphas_Disputed
begin

lemma an_impression_originating_in_an_actual_sensation_can_recur_when_the_original_object_is_absent:
  fixes absent :: "'object"
    and previouslySensed imagined present :: "'object \<Rightarrow> bool"
  assumes "previouslySensed absent"
    "imagined absent \<and> \<not> present absent"
  shows "(previouslySensed absent \<and> imagined absent \<and> \<not> present absent) \<and> \<not> (\<forall> x. imagined x \<longrightarrow> present x)"
  using an_image_retained_in_absence_cannot_by_itself_establish_the_presence_of_its_original[where dreamedPerson=absent and imagined=imagined and present=present, OF assms(2)] assms by blast

lemma activating_a_sensory_trace_and_imparting_a_new_form_to_matter_are_different_operations_even_if_images_have_the_nobler_status:
  fixes activation :: "'act"
    and movesOrgan reactivates givesNewForm :: "'act \<Rightarrow> bool"
  assumes "movesOrgan activation"
    "\<forall> a. movesOrgan a \<longrightarrow> reactivates a"
    "\<not> givesNewForm activation"
  shows "(reactivates activation \<and> \<not> givesNewForm activation) \<and> \<not> (\<forall> a. reactivates a \<longrightarrow> givesNewForm a)"
  using assms by blast

lemma pharaoh_receiving_the_images_and_joseph_understanding_their_sense_can_require_two_recipients_for_one_message:
  fixes pharaoh joseph :: "'person"
    and dream :: "'image"
    and sees interprets :: "'person \<Rightarrow> 'image \<Rightarrow> bool"
    and newImage :: "'person \<Rightarrow> bool"
  assumes "sees pharaoh dream"
    "interprets joseph dream"
    "\<not> newImage joseph"
    "\<not> interprets pharaoh dream"
  shows "(sees pharaoh dream \<and> interprets joseph dream \<and> pharaoh \<noteq> joseph) \<and> \<not> (\<forall> p. interprets p dream \<longrightarrow> newImage p)"
  using augustines_priority_of_understanding_distinguishes_receiving_pharaohs_dream_from_josephs_judgment[where pharaoh=pharaoh and joseph=joseph and dream=dream and saw=sees and interprets=interprets and newImage=newImage, OF assms(1-3)] assms by metis

lemma an_apparent_sensible_property_can_be_corrected_and_a_dream_image_can_be_received_without_an_imputable_false_judgment:
  fixes waking dream :: "'stage"
    and images judges imputed small accepts corrects :: "'stage \<Rightarrow> bool"
  assumes "images waking \<and> judges waking \<and> small waking"
    "corrects waking"
    "\<forall> t. corrects t \<longrightarrow> \<not> accepts t"
    "images dream \<and> \<not> judges dream"
    "\<forall> t. imputed t \<longrightarrow> judges t"
  shows "(small waking \<and> \<not> accepts waking \<and> corrects waking) \<and> (images dream \<and> \<not> imputed dream) \<and> \<not> (\<forall> t. images t \<longrightarrow> imputed t)"
  using an_emotion_colored_appearance_can_be_corrected_while_awake_or_occur_in_sleep_without_an_imputable_judgment[where waking=waking and dream=dream and hasImages=images and usesReason=judges and imputed=imputed and seemsSmall=small and acceptedSmall=accepts and corrects=corrects, OF assms] assms(2) by blast

lemma the_two_instructions_to_joseph_in_dreams_concern_different_actions_under_one_mode_of_revelation:
  fixes marriage flight :: "'message"
    and takeMary leaveForEgypt :: "'action"
    and instruction :: "'message \<Rightarrow> 'action"
    and dream communicated imagined obeyed :: "'message \<Rightarrow> bool"
  assumes "instruction marriage = takeMary \<and> instruction flight = leaveForEgypt"
    "takeMary \<noteq> leaveForEgypt"
    "dream marriage \<and> dream flight"
    "communicated marriage \<and> communicated flight"
    "obeyed marriage \<and> obeyed flight"
    "\<forall> m. dream m \<longrightarrow> imagined m"
  shows "marriage \<noteq> flight \<and> (imagined marriage \<and> communicated marriage \<and> obeyed marriage) \<and> (imagined flight \<and> communicated flight \<and> obeyed flight)"
  using assms by metis

lemma angelic_or_human_causation_of_a_bodily_motion_does_not_change_the_sensory_origin_of_the_trace_reactivated_in_an_image:
  fixes good fallen :: "'agent"
    and trace :: "'image"
    and canMove activates :: "'agent \<Rightarrow> 'image \<Rightarrow> bool"
    and bodily originallySensed :: "'image \<Rightarrow> bool"
  assumes "bodily trace"
    "canMove good trace \<and> canMove fallen trace"
    "\<forall> a i. bodily i \<longrightarrow> canMove a i \<longrightarrow> activates a i"
    "originallySensed trace"
  shows "originallySensed trace \<and> activates good trace \<and> activates fallen trace"
  using the_angelic_account_of_imagination_works_through_bodily_movement[where image=trace and canMoveMedium=canMove and canActivateImage=activates and dependsOnBodilyMotion=bodily] assms by blast

lemma a_new_whole_can_be_imagined_by_combining_previously_sensed_parts_even_when_the_whole_was_never_seen:
  fixes first second colour :: "'part"
    and whole :: "'figure"
    and sensed :: "'part \<Rightarrow> bool"
    and seenWhole imagined :: "'figure \<Rightarrow> bool"
    and partOf :: "'part \<Rightarrow> 'figure \<Rightarrow> bool"
  assumes "\<forall> p. partOf p whole \<longleftrightarrow> (p = first \<or> p = second)"
    "sensed first \<and> sensed second"
    "\<not> seenWhole whole"
    "\<forall> f. (\<forall> p. partOf p f \<longrightarrow> sensed p) \<longrightarrow> imagined f"
    "\<not> sensed colour"
  shows "(imagined whole \<and> \<not> seenWhole whole) \<and> \<not> partOf colour whole"
  using assms by metis

lemma moving_the_organ_cannot_supply_the_missing_sensory_origin_of_a_colour_image_to_one_blind_from_birth:
  fixes blind :: "'person"
    and saw imagines :: "'person \<Rightarrow> 'colour \<Rightarrow> bool"
  assumes "\<forall> c. \<not> saw blind c"
    "\<forall> p c. imagines p c \<longrightarrow> saw p c"
  shows "(\<forall> c. \<not> imagines blind c) \<and> \<not> (\<exists> c. imagines blind c)"
  using assms by blast

lemma the_knower_and_the_learner_can_refer_to_one_truth_in_different_modes_without_a_merger_of_their_essences:
  fixes teacher pupil :: "'agent"
    and truth :: "'truth"
    and mode :: "'agent \<Rightarrow> 'mode"
    and grasps :: "'agent \<Rightarrow> 'truth \<Rightarrow> bool"
    and causesImage :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "grasps teacher truth \<and> grasps pupil truth"
    "causesImage teacher pupil"
    "mode teacher \<noteq> mode pupil"
  shows "(causesImage teacher pupil \<and> teacher \<noteq> pupil) \<and> \<not> (\<forall> a b t. grasps a t \<longrightarrow> grasps b t \<longrightarrow> mode a = mode b)"
  using assms by metis

lemma the_same_teaching_in_parables_can_supply_an_image_to_a_crowd_and_its_explanation_to_other_hearers:
  fixes crowd pupils :: "'recipient"
    and parable :: "'sign"
    and receives understands :: "'recipient \<Rightarrow> 'sign \<Rightarrow> bool"
    and explainedTo :: "'recipient \<Rightarrow> bool"
  assumes "receives crowd parable \<and> receives pupils parable"
    "explainedTo pupils \<and> \<not> explainedTo crowd"
    "\<forall> p. receives p parable \<longrightarrow> explainedTo p \<longrightarrow> understands p parable"
    "\<not> understands crowd parable"
  shows "(receives crowd parable \<and> \<not> understands crowd parable) \<and> understands pupils parable \<and> \<not> (\<forall> p s. receives p s \<longrightarrow> understands p s)"
  using assms by blast

end
