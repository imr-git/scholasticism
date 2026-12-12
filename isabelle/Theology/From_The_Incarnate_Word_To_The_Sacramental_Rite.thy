theory From_The_Incarnate_Word_To_The_Sacramental_Rite
  imports Aquinas_TertiaSacramentalMinistry
begin

lemma the_power_of_a_sacramental_sign_is_received_through_the_humanity_of_the_incarnate_word:
  fixes divinity humanity rite :: "'term"
    and moves :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
    and receivesEfficacy :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
    and independent :: "'term \<Rightarrow> bool"
  assumes union: "moves divinity humanity"
    and institution: "moves humanity rite"
    and instrumentalPower: "(\<forall> x y z. moves x y \<longrightarrow> moves y z \<longrightarrow> receivesEfficacy z x)"
    and separateInstrument: "\<not> independent rite"
  shows "receivesEfficacy rite divinity \<and> \<not> ((\<forall> s. receivesEfficacy s divinity \<longrightarrow> independent s))"
proof -
  obtain mid where left: "moves divinity mid" and right: "moves mid rite"
    using a_joined_instrument_mediates_action_on_a_separate_instrument[where divinity=divinity and humanity=humanity and rite=rite and moves=moves, OF union institution] by blast
  have received: "receivesEfficacy rite divinity" using instrumentalPower left right by blast
  then show ?thesis using separateInstrument by blast
qed

lemma a_sacrament_can_have_grace_as_its_principal_effect_without_imprinting_a_character:
  fixes baptism confirmation orders penance :: "'rite"
    and deputes marks givesGrace :: "'rite \<Rightarrow> bool"
  assumes entrance: "deputes baptism"
    and strength: "deputes confirmation"
    and ministry: "deputes orders"
    and characterRule: "(\<forall> r. deputes r \<longrightarrow> marks r)"
    and restoration: "givesGrace penance"
    and noNewOffice: "\<not> marks penance"
  shows "(marks baptism \<and> marks confirmation \<and> marks orders) \<and> \<not> ((\<forall> r. givesGrace r \<longrightarrow> marks r))"
proof -
  have three: "marks baptism \<and> marks confirmation \<and> marks orders" by (rule the_three_sacramental_designations_are_distinguished_by_their_offices[where baptism=baptism and confirmation=confirmation and orders=orders and deputesForWorship=deputes and imprints=marks, OF entrance strength ministry characterRule])
  show ?thesis using three restoration noNewOffice by blast
qed

lemma different_ministerial_instruments_can_depend_on_one_principal_authority:
  fixes minister rite :: "'instrument"
    and god :: "'principal"
    and actsThrough :: "'principal \<Rightarrow> 'instrument \<Rightarrow> bool"
    and instrumentOf :: "'instrument \<Rightarrow> 'principal \<Rightarrow> bool"
  assumes person: "actsThrough god minister"
    and sign: "actsThrough god rite"
    and agency: "(\<forall> x y. actsThrough x y \<longrightarrow> instrumentOf y x)"
    and distinct: "minister \<noteq> rite"
  shows "(instrumentOf minister god \<and> instrumentOf rite god) \<and> \<not> ((\<forall> i j. instrumentOf i god \<longrightarrow> instrumentOf j god \<longrightarrow> i = j))"
proof -
  have pair: "instrumentOf minister god \<and> instrumentOf rite god" by (rule different_external_ministers_can_belong_to_one_principal_interior_agency[where minister=minister and rite=rite and god=god and actsThrough=actsThrough and instrumentOf=instrumentOf, OF person sign agency])
  show ?thesis using pair distinct by blast
qed

end
