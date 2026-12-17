theory What_Joy_And_Sorrow_Are_About
  imports Moral_Sorrow The_Teachers_Example_And_The_Judgment_Of_Pleasure
begin

lemma approaching_black_entails_leaving_white_while_the_converse_can_fail:
  assumes "\<And>s. white s \<Longrightarrow> \<not> black s" "\<not> white middle \<and> \<not> black middle"
  shows "(\<forall>s. \<not> (white s \<and> black s)) \<and> (\<forall>s. black s \<longrightarrow> \<not> white s) \<and>
    (\<forall>s. \<not> (white s \<and> \<not> white s)) \<and> \<not> (\<forall>s. \<not> white s \<longrightarrow> black s)"
  using assms by blast

lemma justice_and_intemperance_differ_in_genus_without_being_specific_contraries:
  assumes "kind justice \<noteq> kind injustice" "kind injustice = kind excess"
    "matter justice = matter injustice" "matter injustice \<noteq> matter excess"
  shows "(kind justice \<noteq> kind injustice \<and> matter justice = matter injustice) \<and>
    (kind justice \<noteq> kind excess \<and> \<not> (matter justice = matter excess))"
  using assms by auto

lemma the_loss_of_a_friend_and_the_exercise_of_contemplation_admit_independent_appraisals:
  "\<exists>(grieves::(bool \<times> bool) \<Rightarrow> bool) rejoices.
    (\<exists>s. grieves s \<and> rejoices s) \<and> (\<exists>s. grieves s \<and> \<not> rejoices s) \<and>
    (\<exists>s. \<not> grieves s \<and> rejoices s) \<and> (\<exists>s. \<not> grieves s \<and> \<not> rejoices s)"
  by (rule exI[of _ fst], rule exI[of _ snd]) (auto simp: ex_bool_eq)

lemma one_charity_yields_compatible_responses_to_a_neighbors_good_and_evil:
  fixes fromHabit :: "'h \<Rightarrow> 'a \<Rightarrow> bool" and pursues rejects :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and opposed :: "'g \<Rightarrow> 'g \<Rightarrow> bool" and aligned contrary :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes romans: "fromHabit love joy \<and> fromHabit love grief"
    and h_welcome: "pursues joy good" and h_compassion: "rejects grief evil" and h_privation: "opposed good evil"
    and h_direction: "\<forall>x y g e. pursues x g \<longrightarrow> rejects y e \<longrightarrow> opposed g e \<longrightarrow> aligned x y"
    and h_habit: "\<And>h a b. fromHabit h a \<Longrightarrow> fromHabit h b \<Longrightarrow> \<not> contrary a b"
  shows "(aligned joy grief \<and> \<not> contrary joy grief) \<and> \<not> (\<forall>a b. contrary a b)"
proof -
  have "aligned joy grief" by (rule sorrow_and_joy_can_agree_in_direction[where pursues=pursues and rejects=rejects and opposed=opposed and aligned=aligned and good=good and evil=evil and joy=joy and grief=grief, OF h_welcome h_compassion h_privation h_direction])
  with romans h_habit show ?thesis by blast
qed

lemma pauls_injunction_to_share_joy_does_not_extend_to_rejoicing_in_wrongdoing:
  assumes proverbs: "\<exists>a. wrong a \<and> rejoices a" and joy: "\<And>a. rejoices a \<Longrightarrow> delights a"
    and h_object: "\<And>a. wrong a \<Longrightarrow> rejoices a \<Longrightarrow> \<not> good a" and charity: "\<And>a. share a \<Longrightarrow> good a"
  shows "(\<exists>a. delights a \<and> \<not> share a) \<and> \<not> (\<forall>a. delights a \<longrightarrow> share a)"
  using proverbs_supplies_a_counterexample_to_unqualified_goodness_when_joy_takes_wrongdoing_as_its_object[where wrong=wrong and rejoices=rejoices and delights=delights and good=good, OF proverbs joy h_object] charity by blast

lemma relief_and_interference_can_belong_to_the_same_subject_across_different_objects:
  assumes "repose joy" "flight grief" "\<And>a b. repose a \<Longrightarrow> flight b \<Longrightarrow> relieves a b"
    "\<And>a b. flight a \<Longrightarrow> repose b \<Longrightarrow> impedes a b" "\<not> contrary joy grief"
  shows "(relieves joy grief \<and> impedes grief joy) \<and> \<not> (\<forall>a b. relieves a b \<longrightarrow> contrary a b)"
  using assms by blast

lemma strengthening_and_burdening_the_animal_have_opposite_effects_even_when_the_objects_agree:
  fixes initial afterJoy afterGrief :: nat and pursues rejects :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and opposed :: "'g \<Rightarrow> 'g \<Rightarrow> bool" and aligned :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes h_welcome: "pursues joy good" and h_flight: "rejects grief evil" and h_terms: "opposed good evil"
    and h_dir: "\<forall>x y g e. pursues x g \<longrightarrow> rejects y e \<longrightarrow> opposed g e \<longrightarrow> aligned x y"
    and h_up: "initial < afterJoy" and h_down: "afterGrief < initial"
  shows "aligned joy grief \<and> afterGrief < afterJoy \<and> \<not> (afterJoy \<le> afterGrief)"
proof -
  have h: "aligned joy grief" by (rule sorrow_and_joy_can_agree_in_direction[where pursues=pursues and rejects=rejects and opposed=opposed and aligned=aligned and joy=joy and grief=grief and good=good and evil=evil, OF h_welcome h_flight h_terms h_dir])
  have "afterGrief < afterJoy" using h_down h_up by arith
  with h show ?thesis by auto
qed

end
