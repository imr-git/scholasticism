theory Aquinas_The_Field_The_House_And_The_First_Mover
  imports Moral_Need_For_Grace Lombard_Grace_Virtue_And_Exercise_Arguments
begin

lemma a_particular_work_of_fallen_nature_can_require_divine_motion_while_remaining_outside_the_range_of_meritorious_work:
  fixes worker :: "'agent" and house :: "'work"
    and acts moved :: "'agent \<Rightarrow> 'work \<Rightarrow> bool"
    and natural cooperates merits :: "'work \<Rightarrow> bool"
    and wounded needsHealing :: "'agent \<Rightarrow> bool"
  assumes useful: "natural house" and building: "acts worker house"
    and ordinary: "\<not> cooperates house"
    and merit: "\<And>w. merits w \<Longrightarrow> cooperates w"
    and first_mover: "\<And>a w. acts a w \<Longrightarrow> moved a w"
    and condition: "wounded worker" and medicine: "\<And>a. wounded a \<Longrightarrow> needsHealing a"
  shows "((\<exists>w. natural w \<and> acts worker w) \<and> needsHealing worker) \<and>
    (\<exists>w. (natural w \<and> acts worker w) \<and> moved worker w \<and> \<not> cooperates w) \<and>
    \<not> (\<forall>w. (natural w \<and> acts worker w) \<longrightarrow> merits w)"
proof -
  have happened: "natural house \<and> acts worker house" using useful building by blast
  have merit_rule: "\<forall>w. merits w \<longrightarrow> cooperates w" using merit by blast
  have government: "\<forall>w. (natural w \<and> acts worker w) \<longrightarrow> moved worker w"
    using first_mover by blast
  note limited = acting_before_cooperating_grace_leaves_room_for_divine_government_of_the_very_good_one_can_freely_choose[where cultivation=house and temporal="\<lambda>w. natural w \<and> acts worker w" and meritorious=merits and cooperating=cooperates and governed="moved worker", OF happened ordinary merit_rule government]
  have example: "\<exists>w. natural w \<and> acts worker w" using happened by blast
  have healing_rule: "\<forall>a. wounded a \<longrightarrow> needsHealing a" using medicine by blast
  note patient = a_particular_natural_good_does_not_establish_self_sufficiency[where particularGood="\<lambda>a. \<exists>w. natural w \<and> acts a w" and wounded=wounded and needsHealing=needsHealing and agent=worker, OF example condition healing_rule]
  show ?thesis using limited patient by blast
qed

lemma sufficiency_for_the_whole_natural_good_and_sufficiency_for_a_supernatural_work_have_different_limits:
  fixes intact fallen :: "'state"
    and completeNaturalFromNature wounded needsHealing elevated earnsLife :: "'state \<Rightarrow> bool"
  assumes integrity: "completeNaturalFromNature intact" and injury: "wounded fallen"
    and medicine: "\<And>s. wounded s \<Longrightarrow> needsHealing s"
    and impairment: "\<And>s. needsHealing s \<Longrightarrow> \<not> completeNaturalFromNature s"
    and proportion: "\<And>s. earnsLife s \<Longrightarrow> elevated s"
    and without_elevation: "\<not> elevated intact \<and> \<not> elevated fallen"
  shows "(completeNaturalFromNature intact \<and> \<not> earnsLife intact) \<and>
    (\<not> completeNaturalFromNature fallen \<and> needsHealing fallen \<and> \<not> earnsLife fallen) \<and> intact \<noteq> fallen"
proof -
  have healing: "needsHealing fallen" using medicine injury by blast
  have lack: "\<not> completeNaturalFromNature fallen" using impairment healing by blast
  show ?thesis using integrity healing lack proportion without_elevation by blast
qed

end
