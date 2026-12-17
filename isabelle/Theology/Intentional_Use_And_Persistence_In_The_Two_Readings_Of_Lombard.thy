theory Intentional_Use_And_Persistence_In_The_Two_Readings_Of_Lombard
  imports Lombard_Fraction_Sacrifice_And_Minister_Arguments
begin

lemma the_two_readings_of_the_masters_reservation_leave_nonintentional_contact_compatible_with_continuing_presence:
  fixes properOnly departure :: "'r"
    and takes properUse persists :: "'r \<Rightarrow> bool"
  assumes "takes properOnly \<and> takes departure"
    "\<not> properUse properOnly \<and> \<not> properUse departure"
    "persists properOnly \<and> \<not> persists departure"
  shows "(takes properOnly \<and> \<not> properUse properOnly \<and> persists properOnly) \<and> (takes departure \<and> \<not> properUse departure \<and> \<not> persists departure) \<and> \<not> (\<forall> r. \<not> properUse r \<longrightarrow> \<not> persists r)"
proof -
  have readings: "(takes properOnly \<and> \<not> properUse properOnly \<and> persists properOnly) \<and> (takes departure \<and> \<not> properUse departure \<and> \<not> persists departure) \<and> properOnly \<noteq> departure \<and> \<not> (\<forall> r. \<not> properUse r \<longrightarrow> \<not> persists r)"
    by (rule aquinas_allows_two_readings_of_lombards_denial_which_agree_on_sacramental_use_and_differ_on_presence[where properOnly=properOnly and departure=departure and takesSpecies=takes and receivesAsSacrament=properUse and bodyRemains=persists, OF assms(1-3)])
  from readings show ?thesis by blast
qed

end
