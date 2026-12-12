theory Sacramental_Causality
  imports Lombard_Volume Aquinas_Volume
begin

text \<open>In this comparison grace denotes efficient causality for one fixed
  effect. Each rite's status as a sacred sign is an explicit premise.\<close>

theorem sacred_signs_differ_in_efficacy:
  fixes god ashes washing :: 'agent
    and sacred_sign grace soul flesh created within_own_power principal instrumental :: "'agent \<Rightarrow> bool"
    and acts_through :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes ashes_sign: "sacred_sign ashes" and washing_sign: "sacred_sign washing"
    and grace_sanctifies: "\<And>r. grace r \<Longrightarrow> soul r"
    and hebrews_9_13: "flesh ashes"
    and lombards_reading: "flesh ashes \<Longrightarrow> \<not> soul ashes"
    and creator_or_creature: "\<And>a. a = god \<or> created a"
    and principal_power: "\<And>a. principal a \<Longrightarrow> within_own_power a"
    and grace_exceeds_nature: "\<And>a. created a \<Longrightarrow> \<not> within_own_power a"
    and titus_3_5: "saved_through_washing"
    and aquinas_reading: "saved_through_washing \<Longrightarrow> acts_through god washing"
    and operation: "\<And>a i. acts_through a i \<Longrightarrow> grace i"
    and causal_division: "\<And>a. grace a \<Longrightarrow> principal a \<or> instrumental a"
    and washing_distinct: "washing \<noteq> god"
  shows "(\<exists>r. sacred_sign r \<and> grace r \<and> instrumental r \<and> \<not> principal r) \<and>
         (\<exists>r. sacred_sign r \<and> \<not> grace r)"
proof -
  have ashes_effect: "\<not> grace ashes"
    by (rule ashes_do_not_confer_grace[where soul=soul and flesh=flesh])
       (use grace_sanctifies hebrews_9_13 lombards_reading in auto)
  have washing: "grace washing \<and> instrumental washing \<and> \<not> principal washing"
    by (rule baptismal_efficacy_from_created_power[where god=god and washing=washing
          and created=created and within_own_power=within_own_power and acts_through=acts_through
          and efficient=grace and principal=principal and instrumental=instrumental
          and saved_through_washing=saved_through_washing])
       (fact creator_or_creature, fact principal_power, fact grace_exceeds_nature,
        fact titus_3_5, fact aquinas_reading, fact operation, fact causal_division, fact washing_distinct)
  show ?thesis
  proof (rule conjI)
    show "\<exists>r. sacred_sign r \<and> grace r \<and> instrumental r \<and> \<not> principal r"
      using washing_sign washing by (intro exI[of _ washing]) simp
    show "\<exists>r. sacred_sign r \<and> \<not> grace r"
      using ashes_sign ashes_effect by (intro exI[of _ ashes]) simp
  qed
qed

end
