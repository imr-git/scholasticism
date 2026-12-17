theory Qualifying_Created_In_The_Confession_Of_Christ
  imports Concrete_Predication Lombard_Fraction_Sacrifice_And_Minister_Arguments
begin

lemma a_true_human_reading_does_not_license_the_unqualified_creature_formula:
  fixes specified bare :: "'formula" and human divine :: "'respect"
  assumes humanity: "created human" and deity: "\<not> created divine"
    and bothSound: "live specified human \<and> live bare human" and arian: "live bare divine"
    and restriction: "\<And>r. live specified r \<Longrightarrow> r = human"
    and safe: "\<forall>f. (\<exists>r. live f r \<and> created r) \<longrightarrow> \<not> (\<exists>r. live f r \<and> \<not> created r) \<longrightarrow> allowed f"
    and avoid: "\<forall>f. (\<exists>r. live f r \<and> \<not> created r) \<longrightarrow> \<not> allowed f"
  shows "(allowed specified \<and> \<not> allowed bare) \<and> created human \<and> \<not> (\<forall>r. live bare r \<longrightarrow> created r)"
proof -
  let ?sound = "\<lambda>f. \<exists>r. live f r \<and> created r"
  let ?risky = "\<lambda>f. \<exists>r. live f r \<and> \<not> created r"
  have soundCases: "?sound specified \<and> ?sound bare" using bothSound humanity by blast
  have risks: "\<not> ?risky specified \<and> ?risky bare" using restriction humanity arian deity by blast
  from a_name_with_a_sound_marital_sense_can_still_be_unsuitable_in_worship_because_it_can_recall_an_idol[where issi=specified and baali=bare and canMeanHusband="?sound" and canRecallIdol="?risky" and permissibleInWorship=allowed, OF soundCases risks safe avoid]
  have uses: "allowed specified \<and> \<not> allowed bare" by blast
  from arian humanity deity have "created human \<and> \<not> (\<forall>r. live bare r \<longrightarrow> created r)"
    by (rule qualification_removes_a_false_reading)
  with uses show ?thesis by blast
qed

end
