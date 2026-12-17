theory Fearing_What_Is_Present_To_The_Mind
  imports Moral_Fear The_Dog_That_Sees_A_Hare
begin

lemma the_harmful_organic_movement_of_fear_meets_each_of_the_four_descriptions:
  fixes fear responsive appetite sensitive contracts altered harmful organicPassion :: "'e \<Rightarrow> bool"
  assumes afraid: "fear e" and report: "\<forall>x. fear x \<longrightarrow> sensitive x \<and> contracts x"
    and body: "\<forall>x. contracts x \<longrightarrow> altered x" and proper: "\<forall>x. sensitive x \<longrightarrow> altered x \<longrightarrow> organicPassion x"
    and faculty: "\<And>x. sensitive x \<Longrightarrow> appetite x" and reception: "\<And>x. appetite x \<Longrightarrow> responsive x"
    and threat: "\<And>x. fear x \<Longrightarrow> harmful x"
  shows "responsive e \<and> appetite e \<and> (sensitive e \<and> altered e \<and> organicPassion e) \<and> harmful e"
  using fear_is_an_organic_appetitive_passion[OF report body proper afraid] report afraid faculty reception threat body by blast

lemma receiving_an_object_need_not_be_an_appetitive_or_an_injurious_change:
  shows "\<exists>responds desires organic impaired :: nat \<Rightarrow> bool.
    (\<forall>x. impaired x \<longrightarrow> organic x) \<and> (\<forall>x. organic x \<longrightarrow> desires x) \<and> (\<forall>x. desires x \<longrightarrow> responds x) \<and>
    (responds 0 \<and> \<not> desires 0) \<and> (desires 1 \<and> \<not> organic 1) \<and> (organic 2 \<and> \<not> impaired 2) \<and> impaired 3"
  by (rule exI[of _ "\<lambda>x. True"], rule exI[of _ "\<lambda>x. 0 < x"], rule exI[of _ "\<lambda>x. 1 < x"], rule exI[of _ "\<lambda>x. 2 < x"], auto)

lemma an_interior_passion_can_be_a_principle_of_action_without_being_a_habit:
  fixes passion habit :: "'e \<Rightarrow> bool" and moves :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "passion recoil" "moves recoil departure" "\<And>x. passion x \<Longrightarrow> \<not> habit x"
  shows "(\<exists>x. moves recoil x) \<and> \<not> habit recoil \<and> \<not> (\<forall>x. (\<exists>y. moves x y) \<longrightarrow> habit x)"
  using assms by blast

lemma present_apprehension_of_a_later_evil_can_precede_its_presence_in_reality:
  fixes now arrival :: nat and represented :: "nat \<Rightarrow> bool"
  assumes "now < arrival" "represented now"
  defines "physicallyPresent \<equiv> (\<lambda>t. arrival \<le> t)"
  shows "(represented now \<and> \<not> physicallyPresent now) \<and> physicallyPresent arrival \<and> \<not> (\<forall>t. represented t \<longrightarrow> physicallyPresent t)"
  unfolding physicallyPresent_def using assms by auto

lemma an_animal_can_shrink_from_an_unseen_danger_on_seeing_a_present_sign:
  fixes seen avoids :: "'g \<Rightarrow> bool" and prompts :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and sign harm :: "'g"
  assumes visible: "seen sign" and future: "\<not> seen harm" and cue: "prompts sign harm"
    and instinct: "\<And>c e. seen c \<Longrightarrow> prompts c e \<Longrightarrow> avoids e"
  shows "(seen sign \<and> sign \<noteq> harm) \<and> (avoids harm \<and> \<not> seen harm) \<and> \<not> (\<forall>g. avoids g \<longrightarrow> seen g)"
proof -
  have pair: "sign \<noteq> harm \<and> (avoids harm \<and> \<not> seen harm) \<and> \<not> (\<forall>g. avoids g \<longrightarrow> seen g)"
    by (rule a_present_sight_can_move_appetite_toward_a_distinct_unseen_outcome[where prompts=prompts]; fact)
  show ?thesis using visible pair by blast
qed

lemma priority_by_presence_is_compatible_with_a_greater_fear_about_a_different_harm:
  shows "\<exists>future present :: nat \<Rightarrow> nat. (\<forall>g. future g < present g) \<and> (\<exists>a b. present a < future b)"
proof -
  have pair: "Suc 0 < id (2::nat)" by simp
  have later: "\<exists>a b :: nat. Suc a < id b" using pair by blast
  show ?thesis by (rule exI[of _ id], rule exI[of _ Suc], use later in simp)
qed

end
