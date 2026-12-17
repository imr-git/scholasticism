theory Lombard_Avoidability_And_Original_Virtue_Arguments
  imports Lombard_Grace_Virtue_And_Exercise_Arguments
begin

lemma avoidability_with_aid_does_not_entail_avoidability_without_aid:
  fixes possible avoids aided :: "'course \<Rightarrow> bool"
  assumes accountable: "\<exists>c. possible c \<and> avoids c"
    and necessity: "\<forall>c. possible c \<longrightarrow> avoids c \<longrightarrow> aided c"
  shows "(\<exists>c. possible c \<and> avoids c \<and> aided c) \<and> \<not> (\<exists>c. possible c \<and> avoids c \<and> \<not> aided c)"
  using assms by metis

lemma the_human_subject_of_belief_can_also_be_the_recipient_of_its_divine_gift:
  fixes belief :: "'act"
    and willed prepared ours given :: "'act \<Rightarrow> bool"
  assumes consent: "willed belief"
    and gift: "prepared belief"
    and humanity: "\<forall>a. willed a \<longrightarrow> ours a"
    and grace: "\<forall>a. prepared a \<longrightarrow> given a"
  shows "(ours belief \<and> given belief) \<and> \<not> (\<forall>a. ours a \<longrightarrow> \<not> given a)"
  using assms by metis

lemma a_natural_capacity_for_faith_does_not_of_itself_supply_actual_faith:
  fixes unprepared :: "'person"
    and apt given believes :: "'person \<Rightarrow> bool"
  assumes nature: "apt unprepared"
    and absence: "\<not> given unprepared"
    and actuality: "\<forall>p. believes p \<longrightarrow> given p"
  shows "apt unprepared \<and> \<not> (\<forall>p. apt p \<longrightarrow> believes p)"
  using assms by metis

lemma a_need_for_preparation_before_the_fall_does_not_presuppose_enslavement_to_sin:
  fixes original :: "'state"
    and needsPreparation needsRelease enslaved :: "'state \<Rightarrow> bool"
  assumes incomplete: "needsPreparation original"
    and innocence: "\<not> enslaved original"
    and release: "\<forall>s. needsRelease s \<longrightarrow> enslaved s"
  shows "needsPreparation original \<and> \<not> (\<forall>s. needsPreparation s \<longrightarrow> needsRelease s)"
  using assms by metis

lemma barring_the_unworthy_from_the_tree_does_not_remove_the_promise_to_the_obedient:
  fixes upright fallen :: "'course"
    and perseveres access lives :: "'course \<Rightarrow> bool"
  assumes constancy: "perseveres upright"
    and promise: "\<forall>c. perseveres c \<longrightarrow> access c \<and> lives c"
    and barred: "\<not> access fallen"
  shows "lives upright \<and> fallen \<noteq> upright"
  using assms by metis

lemma one_eating_of_the_tree_need_not_confer_the_effect_assigned_to_repeated_eating:
  fixes garden :: "'course"
    and ate repeated secured :: "'course \<Rightarrow> bool"
  assumes permittedFruit: "ate garden"
    and once: "\<not> repeated garden"
    and condition: "\<forall>c. secured c \<longrightarrow> repeated c"
  shows "ate garden \<and> \<not> (\<forall>c. ate c \<longrightarrow> secured c)"
  using assms by metis

lemma the_sermons_account_of_stripping_adam_distinguishes_original_possession_of_the_named_gifts_from_their_loss:
  fixes first fallen :: "'stage"
    and chastity temperance charity immortality :: "'gift"
    and lost :: "'gift \<Rightarrow> bool"
    and has :: "'stage \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes chaste: "lost chastity"
    and temperate: "lost temperance"
    and love: "lost charity"
    and life: "lost immortality"
    and deprivation: "\<forall>g. lost g \<longrightarrow> (has first g \<and> \<not> has fallen g)"
  shows "(has first chastity \<and> has first temperance \<and> has first charity \<and> has first immortality) \<and> (\<not> has fallen chastity \<and> \<not> has fallen temperance \<and> \<not> has fallen charity \<and> \<not> has fallen immortality) \<and> (first \<noteq> fallen \<and> \<not> (\<forall>t. \<not> has t charity))"
proof -
 have cases: "(has first chastity \<and> \<not> has fallen chastity) \<and> (has first temperance \<and> \<not> has fallen temperance) \<and> (has first charity \<and> \<not> has fallen charity) \<and> (has first immortality \<and> \<not> has fallen immortality)" using deprivation chaste temperate love life by blast
 have original: "has first charity" and violation: "\<not> has fallen charity" using cases by blast+
 note temporal = loss_at_the_fall_does_not_exclude_prior_virtue[where before=first and fall=fallen and virtuous="\<lambda>t. has t charity", OF original violation]
 show ?thesis using cases temporal by blast
qed

lemma the_homily_as_quoted_in_the_two_scholastic_works_identifies_two_virtues_in_common_but_only_one_quotation_explicitly_names_charity:
  fixes chastity temperance charity brightness :: "'quality"
    and lombard aquinas :: "'quality \<Rightarrow> bool"
  assumes lword: "\<forall>x. lombard x \<longleftrightarrow> (x = chastity \<or> x = temperance \<or> x = charity)"
    and aword: "\<forall>x. aquinas x \<longleftrightarrow> (x = chastity \<or> x = temperance \<or> x = brightness)"
    and dist1: "charity \<noteq> chastity"
    and dist2: "charity \<noteq> temperance"
    and dist3: "charity \<noteq> brightness"
  shows "(lombard chastity \<and> aquinas chastity \<and> lombard temperance \<and> aquinas temperance) \<and> (lombard charity \<and> aquinas brightness \<and> \<not> aquinas charity) \<and> \<not> (\<forall>x. lombard x \<longrightarrow> aquinas x)"
  using assms by metis

lemma ambroses_account_of_adams_adherence_and_his_reading_of_the_psalm_supply_distinct_reasons_for_the_masters_judgment_about_virtue:
  fixes first fall :: "'state"
    and adheres sins blessed hasVirtue :: "'state \<Rightarrow> bool"
  assumes attachment: "adheres first"
    and fidelity: "\<forall>s. adheres s \<longrightarrow> \<not> sins s"
    and transgression: "sins fall"
    and psalm: "blessed first"
    and requirement: "\<forall>s. blessed s \<longrightarrow> hasVirtue s"
  shows "(adheres first \<and> \<not> sins first \<and> \<not> adheres fall) \<and> (blessed first \<and> hasVirtue first) \<and> (first \<noteq> fall \<and> \<not> (\<forall>s. \<not> hasVirtue s))"
  using assms by metis

lemma an_act_that_requires_grace_to_be_meritorious_cannot_earn_the_first_help_before_that_help_is_received:
  fixes first :: "nat"
    and whenAct :: "'act \<Rightarrow> nat"
    and merits consents helped :: "'act \<Rightarrow> bool"
  assumes voluntary: "\<forall>x. merits x \<longrightarrow> consents x"
    and need: "\<forall>x. merits x \<longrightarrow> helped x"
    and firstHelp: "\<forall>x. helped x \<longrightarrow> first \<le> whenAct x"
  shows "(\<forall>x. merits x \<longrightarrow> consents x \<and> first \<le> whenAct x) \<and> \<not> (\<exists>x. merits x \<and> whenAct x < first) \<and> (\<forall>x. whenAct x < first \<longrightarrow> \<not> merits x)"
proof -
 note earlier = meritorious_act_requires_consent_and_aid[where merits=merits and consents=consents and helped=helped, OF voluntary need]
 have order: "\<And>x. merits x \<Longrightarrow> consents x \<and> first \<le> whenAct x" using earlier firstHelp by blast
 have later: "\<And>x. merits x \<Longrightarrow> first \<le> whenAct x" using order by blast
 have none: "\<And>x. whenAct x < first \<Longrightarrow> \<not> merits x" by (meson later not_le)
 show ?thesis using none order by blast
qed

lemma a_difference_in_ease_between_two_successful_courses_already_assumes_the_disputed_unaided_success:
  fixes possible fulfills helped :: "'course \<Rightarrow> bool"
    and difficulty :: "'course \<Rightarrow> nat"
  assumes answerable: "\<exists>x. possible x \<and> fulfills x"
    and necessary: "\<forall>x. possible x \<longrightarrow> fulfills x \<longrightarrow> helped x"
  shows "(\<exists>x. possible x \<and> fulfills x \<and> helped x) \<and> \<not> (\<exists>x y. possible x \<and> fulfills x \<and> helped x \<and> possible y \<and> fulfills y \<and> \<not> helped y \<and> difficulty x < difficulty y)"
proof -
 note cases = avoidability_with_aid_does_not_entail_avoidability_without_aid[where possible=possible and avoids=fulfills and aided=helped, OF answerable necessary]
 show ?thesis using cases by blast
qed

lemma the_prayers_for_conversion_growth_and_perseverance_require_each_of_the_named_goods_to_be_askable_as_a_divine_gift:
  fixes resister faithful :: "'person"
    and conversion increase perseverance :: "'gift"
    and asksGod canReceiveFromGod exclusivelySelf :: "'person \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes firstPetition: "asksGod resister conversion"
    and growthPetition: "asksGod faithful increase"
    and lastPetition: "asksGod faithful perseverance"
    and sound: "\<forall>p g. asksGod p g \<longrightarrow> canReceiveFromGod p g"
    and exclusive: "\<forall>p g. exclusivelySelf p g \<longrightarrow> \<not> canReceiveFromGod p g"
  shows "(canReceiveFromGod resister conversion \<and> canReceiveFromGod faithful increase \<and> canReceiveFromGod faithful perseverance) \<and> (\<not> exclusivelySelf resister conversion \<and> \<not> exclusivelySelf faithful increase \<and> \<not> exclusivelySelf faithful perseverance) \<and> \<not> (\<forall>p g. asksGod p g \<longrightarrow> exclusivelySelf p g)"
proof -
 have x: "canReceiveFromGod resister conversion" using sound firstPetition by blast
 have y: "canReceiveFromGod faithful increase" using sound growthPetition by blast
 have z: "canReceiveFromGod faithful perseverance" using sound lastPetition by blast
 show ?thesis using x y z exclusive firstPetition by blast
qed

lemma the_profession_that_we_always_need_help_leaves_open_whether_the_help_acknowledged_includes_a_gift_of_charity:
  fixes instruction inner :: "'reading"
    and grantsTeaching grantsCharity admitsHelp :: "'reading \<Rightarrow> bool"
  assumes outward: "grantsTeaching instruction"
    and limit: "\<not> grantsCharity instruction"
    and inward: "grantsCharity inner"
    and generalTeaching: "\<forall>r. grantsTeaching r \<longrightarrow> admitsHelp r"
    and generalCharity: "\<forall>r. grantsCharity r \<longrightarrow> admitsHelp r"
  shows "(admitsHelp instruction \<and> admitsHelp inner) \<and> instruction \<noteq> inner \<and> \<not> (\<forall>r. admitsHelp r \<longrightarrow> grantsCharity r) \<and> \<not> (\<forall>r. admitsHelp r \<longrightarrow> \<not> grantsCharity r)"
  using assms by metis

lemma the_will_by_which_one_can_sin_or_live_rightly_needs_liberation_and_help_to_live_rightly:
  fixes wrong good :: "'course"
    and possible sins upright voluntary freed helped :: "'course \<Rightarrow> bool"
  assumes acts: "sins wrong \<and> upright good"
    and opposed: "\<forall>x. sins x \<longrightarrow> \<not> upright x"
    and agency: "\<forall>x. sins x \<or> upright x \<longrightarrow> voluntary x"
    and openGood: "possible good"
    and liberation: "\<forall>x. upright x \<longrightarrow> freed x"
    and assistance: "\<forall>x. upright x \<longrightarrow> helped x"
  shows "(voluntary wrong \<and> voluntary good \<and> wrong \<noteq> good) \<and> (freed good \<and> helped good) \<and> \<not> (\<exists>x. possible x \<and> upright x \<and> \<not> helped x) \<and> \<not> (\<forall>x. voluntary x \<longrightarrow> upright x)"
proof -
 have wrongWill: "voluntary wrong" and goodWill: "voluntary good" using acts agency by blast+
 have differences: "wrong \<noteq> good" and bad: "\<not> upright wrong" using acts opposed by blast+
 have can: "\<exists>x. possible x \<and> upright x" using openGood acts by blast
 have needs: "\<forall>x. possible x \<longrightarrow> upright x \<longrightarrow> helped x" using assistance by blast
 note options = avoidability_with_aid_does_not_entail_avoidability_without_aid[where possible=possible and avoids=upright and aided=helped, OF can needs]
 show ?thesis using acts liberation assistance wrongWill goodWill differences bad options by blast
qed

lemma the_hypothetical_nature_which_could_never_will_good_lacks_the_condition_for_personal_blame_for_its_omission:
  fixes supposed :: "'subject"
    and darkness :: "'origin"
    and fromOrigin :: "'subject \<Rightarrow> 'origin \<Rightarrow> bool"
    and goodByChoice canWillGood didGood blamedForOmission :: "'subject \<Rightarrow> bool"
  assumes hypothesis: "fromOrigin supposed darkness \<longrightarrow> \<not> canWillGood supposed"
    and act: "\<forall>x. didGood x \<longrightarrow> goodByChoice x"
    and choice: "\<forall>x. goodByChoice x \<longrightarrow> canWillGood x"
    and imputation: "\<forall>x. blamedForOmission x \<longrightarrow> canWillGood x"
  shows "(fromOrigin supposed darkness \<longrightarrow> \<not> didGood supposed \<and> \<not> blamedForOmission supposed) \<and> (blamedForOmission supposed \<longrightarrow> \<not> fromOrigin supposed darkness)"
  using assms by metis

lemma the_objection_about_infants_conflates_blame_for_a_personal_omission_with_liability_by_origin:
  fixes infant ancestor :: "'person"
    and couldObey disobeyed ownFault liable :: "'person \<Rightarrow> bool"
    and descends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes infantCapacity: "\<not> couldObey infant"
    and first: "couldObey ancestor \<and> disobeyed ancestor"
    and lineage: "descends infant ancestor"
    and personal: "\<forall>x. ownFault x \<longrightarrow> couldObey x"
    and origin: "\<forall>x y. descends x y \<longrightarrow> couldObey y \<longrightarrow> disobeyed y \<longrightarrow> liable x"
  shows "(\<not> ownFault infant \<and> liable infant) \<and> (ancestor \<noteq> infant \<and> couldObey ancestor \<and> disobeyed ancestor) \<and> \<not> (\<forall>x. liable x \<longrightarrow> ownFault x)"
  using assms by metis

end
