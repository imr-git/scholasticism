theory Lombard_Sacramental_Signs
  imports Main
begin

lemma no_grace_without_sanctification:
  assumes grace_sanctifies: "\<And>x. grace x \<Longrightarrow> soul x"
    and no_cleansing: "\<not> soul r"
  shows "\<not> grace r"
  using assms by blast

text \<open>Sentences IV, d. 1, c. 4. The witness is the purification of
  Hebrews 9:13. Lombard's restriction concerns the efficacy of that rite.\<close>

lemma ashes_do_not_confer_grace:
  assumes grace_sanctifies: "\<And>r. grace r \<Longrightarrow> soul r"
    and hebrews_9_13: "flesh ashes"
    and lombards_reading: "flesh ashes \<Longrightarrow> \<not> soul ashes"
  shows "\<not> grace ashes"
  by (rule no_grace_without_sanctification[where soul=soul])
     (use assms in auto)

theorem proper_sacraments_among_signs:
  fixes ashes :: 'rite
    and proper sacred_sign grace soul flesh :: "'rite \<Rightarrow> bool"
  assumes proper_sign: "\<And>r. proper r \<Longrightarrow> sacred_sign r"
    and proper_efficacy: "\<And>r. proper r \<Longrightarrow> grace r"
    and grace_sanctifies: "\<And>r. grace r \<Longrightarrow> soul r"
    and figure: "sacred_sign ashes"
    and hebrews_9_13: "flesh ashes"
    and lombards_reading: "flesh ashes \<Longrightarrow> \<not> soul ashes"
  shows "(\<forall>r. proper r \<longrightarrow> sacred_sign r) \<and> (\<exists>r. sacred_sign r \<and> \<not> proper r)"
proof -
  have "\<not> grace ashes"
    by (rule ashes_do_not_confer_grace[where soul=soul and flesh=flesh]) (use assms in auto)
  with proper_sign proper_efficacy figure show ?thesis by blast
qed

theorem bodily_cleansing_allows_spiritual_cleansing:
  "\<exists>proper sign grace soul flesh :: unit \<Rightarrow> bool.
     (\<forall>r. proper r \<longrightarrow> sign r) \<and> (\<forall>r. proper r \<longrightarrow> grace r) \<and>
     (\<forall>r. grace r \<longrightarrow> soul r) \<and> sign () \<and> flesh () \<and> soul () \<and>
     (\<forall>r. sign r \<longrightarrow> proper r)"
  by (intro exI[of _ "\<lambda>_. True"]) simp

end
