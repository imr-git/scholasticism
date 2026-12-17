theory Aquinas_LikenessBeforeTheImageAndLikenessAsItsPerfection
  imports Aquinas_TheHorseTheStoneAndTheObjectOfAnInteriorWord
begin

lemma the_genus_of_likeness_includes_every_image_even_though_some_of_its_members_fall_outside_the_species:
  fixes copy twin :: "'subject"
    and alike image :: "'subject \<Rightarrow> bool"
  assumes "\<forall> x. image x \<longrightarrow> alike x"
    "image copy"
    "alike twin \<and> \<not> image twin"
  shows "(\<exists> x. alike x \<and> image x) \<and> (\<exists> x. alike x \<and> \<not> image x) \<and> \<not> (\<forall> x. alike x \<longrightarrow> image x)"
  using assms by blast

lemma the_reference_of_an_image_to_divine_essence_does_not_exclude_a_broader_resemblance_taken_from_immortality:
  fixes soul :: "'subject"
    and incorruptible understands broad proper :: "'subject \<Rightarrow> bool"
  assumes "incorruptible soul \<and> understands soul"
    "\<forall> x. incorruptible x \<longrightarrow> broad x"
    "\<forall> x. understands x \<longrightarrow> proper x"
  shows "(broad soul \<and> proper soul) \<and> \<not> (\<forall> x. proper x \<longrightarrow> \<not> broad x)"
  using assms by blast

lemma one_gracious_perfection_can_be_an_image_under_the_three_grade_account_and_a_perfecting_likeness_under_a_different_account:
  fixes just :: "'person"
    and hasGrace virtuous renewed like :: "'person \<Rightarrow> bool"
  assumes "hasGrace just \<and> virtuous just"
    "\<forall> x. hasGrace x \<longrightarrow> renewed x"
    "\<forall> x. virtuous x \<longrightarrow> like x"
  shows "(renewed just \<and> like just) \<and> \<not> (\<forall> x. renewed x \<longrightarrow> \<not> like x)"
  using assms by blast

lemma the_operation_of_one_will_can_have_two_objects_which_play_different_roles_in_its_likeness_to_god:
  fixes word virtue :: "'object"
    and lovedByWill wordAsKnown virtueAsGood :: "'object \<Rightarrow> bool"
  assumes "lovedByWill word \<and> lovedByWill virtue"
    "wordAsKnown word \<and> \<not> virtueAsGood word"
    "virtueAsGood virtue"
  shows "(lovedByWill word \<and> lovedByWill virtue) \<and> word \<noteq> virtue \<and> \<not> (\<forall> x. lovedByWill x \<longrightarrow> virtueAsGood x)"
  using assms by blast

lemma a_nonredundant_reading_of_the_two_terms_of_genesis_can_be_given_without_claiming_that_two_words_always_name_two_realities:
  fixes mind lower :: "'subject"
    and image like :: "'subject \<Rightarrow> bool"
  assumes "image mind"
    "\<forall> x. image x \<longrightarrow> like x"
    "like lower \<and> \<not> image lower"
  shows "(image mind \<and> like mind) \<and> \<not> (\<forall> x. image x \<longleftrightarrow> like x)"
  using assms by blast

lemma common_likeness_precedes_the_image_while_accurate_likeness_requires_more_than_having_some_recognizable_portrait:
  fixes lower portrait :: "'subject"
    and commonPerfection copiesSpecies broad image finished :: "'subject \<Rightarrow> bool"
  assumes "commonPerfection lower"
    "\<forall> x. commonPerfection x \<longrightarrow> broad x"
    "\<forall> x. image x \<longrightarrow> copiesSpecies x"
    "\<not> copiesSpecies lower"
    "image portrait \<and> \<not> finished portrait"
    "\<forall> x. image x \<longrightarrow> broad x"
    "\<forall> x. finished x \<longrightarrow> image x"
  shows "((\<forall> x. finished x \<longrightarrow> image x) \<and> \<not> (\<forall> x. image x \<longrightarrow> finished x)) \<and> ((\<forall> x. image x \<longrightarrow> broad x) \<and> \<not> (\<forall> x. broad x \<longrightarrow> image x))"
  using likeness_can_be_more_extensive_than_image[where creature=lower and like=broad and image=image and commonPerfection=commonPerfection and copiesSpecies=copiesSpecies, OF assms(1,2,3,4)] assms(5,6,7) by blast

lemma limits_of_resemblance_in_augustines_dialogue_on_the_soul_do_not_allow_its_immortality_to_be_identified_with_uncreated_power:
  fixes soul god portrait body :: "'subject"
    and makeImmortal bodilyAction :: "'power"
    and immortal :: "'subject \<Rightarrow> bool"
    and possesses :: "'subject \<Rightarrow> 'power \<Rightarrow> bool"
    and resembles :: "'subject \<Rightarrow> 'subject \<Rightarrow> bool"
  assumes "immortal god"
    "immortal soul"
    "possesses god makeImmortal"
    "\<not> possesses soul makeImmortal"
    "resembles soul god"
    "resembles portrait body"
    "possesses body bodilyAction"
    "\<not> possesses portrait bodilyAction"
  shows "(immortal soul \<and> immortal god \<and> resembles soul god \<and> soul \<noteq> god) \<and> \<not> (\<forall> x. immortal x \<longrightarrow> possesses x makeImmortal) \<and> \<not> (\<forall> x y p. resembles x y \<longrightarrow> possesses y p \<longrightarrow> possesses x p)"
  using the_immortality_of_the_soul_as_a_created_likeness_does_not_give_it_the_creators_power_to_make_an_immortal_being[where soul=soul and god=god and portrait=portrait and body=body and makeImmortal=makeImmortal and bodilyAction=bodilyAction and immortal=immortal and possesses=possesses and resembles=resembles, OF assms] assms(2,4) by blast

lemma a_distinction_between_lesser_resemblance_and_perfecting_resemblance_preserves_the_common_likeness_in_every_image:
  fixes sketch corrected :: "'time"
    and image like accurate :: "'time \<Rightarrow> bool"
  assumes "image sketch \<and> image corrected"
    "\<forall> t. image t \<longrightarrow> like t"
    "\<not> accurate sketch \<and> accurate corrected"
  shows "(like sketch \<and> like corrected) \<and> sketch \<noteq> corrected \<and> \<not> (\<forall> t. image t \<longrightarrow> accurate t)"
  using assms by blast

lemma the_simplicity_of_an_essence_and_the_operation_proper_to_intellect_have_different_scopes:
  fixes other :: "'subject"
    and common intellectual proper :: "'subject \<Rightarrow> bool"
  assumes "common other \<and> \<not> intellectual other"
    "\<forall> x. proper x \<longrightarrow> intellectual x"
  shows "(common other \<and> \<not> proper other) \<and> \<not> (\<forall> x. common x \<longrightarrow> proper x)"
  using assms by blast

lemma a_disposition_toward_virtue_can_be_present_before_its_perfect_exercise_without_confusing_natural_seeds_with_the_gracious_image:
  fixes beginning mature :: "'state"
    and seed exercise :: "'state \<Rightarrow> bool"
  assumes "seed beginning \<and> \<not> exercise beginning"
    "seed mature \<and> exercise mature"
  shows "(seed beginning \<and> seed mature) \<and> beginning \<noteq> mature \<and> \<not> (\<forall> s. seed s \<longrightarrow> exercise s)"
  using assms by blast

lemma love_of_the_known_word_and_love_of_virtue_have_distinguishable_objects_even_when_both_belong_to_the_same_will:
  fixes intellectual moral :: "'act"
    and word virtue :: "'object"
    and target :: "'act \<Rightarrow> 'object"
    and willAct :: "'act \<Rightarrow> bool"
  assumes "target intellectual = word \<and> target moral = virtue"
    "word \<noteq> virtue"
    "willAct intellectual \<and> willAct moral"
  shows "(willAct intellectual \<and> willAct moral) \<and> intellectual \<noteq> moral \<and> \<not> (\<forall> x y. willAct x \<longrightarrow> willAct y \<longrightarrow> target x = target y)"
  using assms by metis

lemma the_three_objections_to_the_masters_distinctions_visit_the_three_accounts_of_likeness_in_a_different_order:
  fixes first second third objTwo objThree objFour :: "'reading"
    and powers justice knowledge love otherFeatures essence :: "'ground"
    and imageBasis likenessBasis :: "'reading \<Rightarrow> 'ground"
  assumes "imageBasis first = powers \<and> likenessBasis first = justice"
    "imageBasis second = knowledge \<and> likenessBasis second = love"
    "imageBasis third = otherFeatures \<and> likenessBasis third = essence"
    "justice \<noteq> love \<and> justice \<noteq> essence \<and> love \<noteq> essence"
    "objTwo = third \<and> objThree = first \<and> objFour = second"
  shows "(likenessBasis objTwo = essence \<and> likenessBasis objThree = justice \<and> likenessBasis objFour = love) \<and> (objTwo \<noteq> objThree \<and> objTwo \<noteq> objFour \<and> objThree \<noteq> objFour)"
  using the_three_distributions_of_image_and_likeness_in_the_created_mind_assign_different_grounds_to_the_same_pair_of_names[where first=first and second=second and third=third and faculties=powers and justice=justice and knowledge=knowledge and love=love and otherFeatures=otherFeatures and essence=essence and imageGround=imageBasis and likenessGround=likenessBasis, OF assms(1,2,3,4)] assms(5) by blast

end
