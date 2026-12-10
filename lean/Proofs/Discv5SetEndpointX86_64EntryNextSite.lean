import Proofs.Discv5SetEndpointX86_64CallResumes

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem entry_ordinary_next_site {base : Val} {s : Cpu} {i : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction i) s).ms = none)
    (atPC : s.rip = entrySitePC base i)
    (a : i.val ≠ 50) (b : i.val ≠ 64) (c : i.val ≠ 69) (d : i.val ≠ 80) :
    ∃ j : EntrySite, (step (entryInstruction i) s).rip = entrySitePC base j := by
  have member := entry_ordinary_member i a b c d
  simp only [entryOrdinarySites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have pc := entry_site_pc_0 s live nextLive
    have edge := pc
    refine ⟨1, ?_⟩
    rw [edge,atPC]
    change base + 0#64 + BitVec.ofInt 64 (1) = base + 1#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_1 s live nextLive
    have edge := pc
    refine ⟨2, ?_⟩
    rw [edge,atPC]
    change base + 1#64 + BitVec.ofInt 64 (1) = base + 2#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_2 s live nextLive
    have edge := pc
    refine ⟨3, ?_⟩
    rw [edge,atPC]
    change base + 2#64 + BitVec.ofInt 64 (2) = base + 4#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_3 s live nextLive
    have edge := pc
    refine ⟨4, ?_⟩
    rw [edge,atPC]
    change base + 4#64 + BitVec.ofInt 64 (2) = base + 6#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_4 s live nextLive
    have edge := pc
    refine ⟨5, ?_⟩
    rw [edge,atPC]
    change base + 6#64 + BitVec.ofInt 64 (2) = base + 8#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_5 s live nextLive
    have edge := pc
    refine ⟨6, ?_⟩
    rw [edge,atPC]
    change base + 8#64 + BitVec.ofInt 64 (2) = base + 10#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_6 s live nextLive
    have edge := pc
    refine ⟨7, ?_⟩
    rw [edge,atPC]
    change base + 10#64 + BitVec.ofInt 64 (4) = base + 14#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_7 s live nextLive
    have edge := pc
    refine ⟨8, ?_⟩
    rw [edge,atPC]
    change base + 14#64 + BitVec.ofInt 64 (3) = base + 17#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_8 s live nextLive
    have edge := pc
    refine ⟨9, ?_⟩
    rw [edge,atPC]
    change base + 17#64 + BitVec.ofInt 64 (3) = base + 20#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_9 s live nextLive
    have edge := pc
    refine ⟨10, ?_⟩
    rw [edge,atPC]
    change base + 20#64 + BitVec.ofInt 64 (3) = base + 23#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_10 s live nextLive
    have edge := pc
    refine ⟨11, ?_⟩
    rw [edge,atPC]
    change base + 23#64 + BitVec.ofInt 64 (3) = base + 26#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_11 s live nextLive
    have edge := pc
    refine ⟨12, ?_⟩
    rw [edge,atPC]
    change base + 26#64 + BitVec.ofInt 64 (3) = base + 29#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_12 s live nextLive
    have edge := pc
    refine ⟨13, ?_⟩
    rw [edge,atPC]
    change base + 29#64 + BitVec.ofInt 64 (7) = base + 36#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_13 s live nextLive
    have edge := pc
    refine ⟨14, ?_⟩
    rw [edge,atPC]
    change base + 36#64 + BitVec.ofInt 64 (4) = base + 40#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_14 s live nextLive
    have edge := pc
    refine ⟨15, ?_⟩
    rw [edge,atPC]
    change base + 40#64 + BitVec.ofInt 64 (3) = base + 43#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_15 s live nextLive
    have edge := pc
    refine ⟨16, ?_⟩
    rw [edge,atPC]
    change base + 43#64 + BitVec.ofInt 64 (4) = base + 47#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_16 s live nextLive
    rcases pc with edge | edge
    · refine ⟨17, ?_⟩
      rw [edge,atPC]
      change base + 47#64 + BitVec.ofInt 64 (2) = base + 49#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨37, ?_⟩
      rw [edge,atPC]
      change base + 47#64 + BitVec.ofInt 64 (65) = base + 112#64
      rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_17 s live nextLive
    have edge := pc
    refine ⟨18, ?_⟩
    rw [edge,atPC]
    change base + 49#64 + BitVec.ofInt 64 (4) = base + 53#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_18 s live nextLive
    have edge := pc
    refine ⟨19, ?_⟩
    rw [edge,atPC]
    change base + 53#64 + BitVec.ofInt 64 (8) = base + 61#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_19 s live nextLive
    have edge := pc
    refine ⟨20, ?_⟩
    rw [edge,atPC]
    change base + 61#64 + BitVec.ofInt 64 (4) = base + 65#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_20 s live nextLive
    have edge := pc
    refine ⟨21, ?_⟩
    rw [edge,atPC]
    change base + 65#64 + BitVec.ofInt 64 (4) = base + 69#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_21 s live nextLive
    have edge := pc
    refine ⟨22, ?_⟩
    rw [edge,atPC]
    change base + 69#64 + BitVec.ofInt 64 (2) = base + 71#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_22 s live nextLive
    have edge := pc
    refine ⟨23, ?_⟩
    rw [edge,atPC]
    change base + 71#64 + BitVec.ofInt 64 (3) = base + 74#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_23 s live nextLive
    rcases pc with edge | edge
    · refine ⟨24, ?_⟩
      rw [edge,atPC]
      change base + 74#64 + BitVec.ofInt 64 (2) = base + 76#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨33, ?_⟩
      rw [edge,atPC]
      change base + 74#64 + BitVec.ofInt 64 (28) = base + 102#64
      rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_24 s live nextLive
    have edge := pc
    refine ⟨25, ?_⟩
    rw [edge,atPC]
    change base + 76#64 + BitVec.ofInt 64 (3) = base + 79#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_25 s live nextLive
    rcases pc with edge | edge
    · refine ⟨26, ?_⟩
      rw [edge,atPC]
      change base + 79#64 + BitVec.ofInt 64 (2) = base + 81#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨40, ?_⟩
      rw [edge,atPC]
      change base + 79#64 + BitVec.ofInt 64 (46) = base + 125#64
      rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_26 s live nextLive
    have edge := pc
    refine ⟨27, ?_⟩
    rw [edge,atPC]
    change base + 81#64 + BitVec.ofInt 64 (5) = base + 86#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_27 s live nextLive
    have edge := pc
    refine ⟨28, ?_⟩
    rw [edge,atPC]
    change base + 86#64 + BitVec.ofInt 64 (5) = base + 91#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_28 s live nextLive
    have edge := pc
    refine ⟨29, ?_⟩
    rw [edge,atPC]
    change base + 91#64 + BitVec.ofInt 64 (2) = base + 93#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_29 s live nextLive
    rcases pc with edge | edge
    · refine ⟨30, ?_⟩
      rw [edge,atPC]
      change base + 93#64 + BitVec.ofInt 64 (2) = base + 95#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨35, ?_⟩
      rw [edge,atPC]
      change base + 93#64 + BitVec.ofInt 64 (14) = base + 107#64
      rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_30 s live nextLive
    rcases pc with edge | edge
    · refine ⟨31, ?_⟩
      rw [edge,atPC]
      change base + 95#64 + BitVec.ofInt 64 (2) = base + 97#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨40, ?_⟩
      rw [edge,atPC]
      change base + 95#64 + BitVec.ofInt 64 (30) = base + 125#64
      rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_31 s live nextLive
    have edge := pc
    refine ⟨32, ?_⟩
    rw [edge,atPC]
    change base + 97#64 + BitVec.ofInt 64 (3) = base + 100#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_32 s live nextLive
    have edge := pc
    refine ⟨22, ?_⟩
    rw [edge,atPC]
    change base + 100#64 + BitVec.ofInt 64 (-29) = base + 71#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_33 s live nextLive
    have edge := pc
    refine ⟨34, ?_⟩
    rw [edge,atPC]
    change base + 102#64 + BitVec.ofInt 64 (3) = base + 105#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_34 s live nextLive
    rcases pc with edge | edge
    · refine ⟨35, ?_⟩
      rw [edge,atPC]
      change base + 105#64 + BitVec.ofInt 64 (2) = base + 107#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨56, ?_⟩
      rw [edge,atPC]
      change base + 105#64 + BitVec.ofInt 64 (97) = base + 202#64
      rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_35 s live nextLive
    have edge := pc
    refine ⟨36, ?_⟩
    rw [edge,atPC]
    change base + 107#64 + BitVec.ofInt 64 (3) = base + 110#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_36 s live nextLive
    have edge := pc
    refine ⟨15, ?_⟩
    rw [edge,atPC]
    change base + 110#64 + BitVec.ofInt 64 (-67) = base + 43#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_37 s live nextLive
    have edge := pc
    refine ⟨38, ?_⟩
    rw [edge,atPC]
    change base + 112#64 + BitVec.ofInt 64 (5) = base + 117#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_38 s live nextLive
    rcases pc with edge | edge
    · refine ⟨39, ?_⟩
      rw [edge,atPC]
      change base + 117#64 + BitVec.ofInt 64 (6) = base + 123#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨72, ?_⟩
      rw [edge,atPC]
      change base + 117#64 + BitVec.ofInt 64 (148) = base + 265#64
      rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_39 s live nextLive
    have edge := pc
    refine ⟨53, ?_⟩
    rw [edge,atPC]
    change base + 123#64 + BitVec.ofInt 64 (64) = base + 187#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_40 s live nextLive
    have edge := pc
    refine ⟨41, ?_⟩
    rw [edge,atPC]
    change base + 125#64 + BitVec.ofInt 64 (5) = base + 130#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_41 s live nextLive
    rcases pc with edge | edge
    · refine ⟨42, ?_⟩
      rw [edge,atPC]
      change base + 130#64 + BitVec.ofInt 64 (6) = base + 136#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨72, ?_⟩
      rw [edge,atPC]
      change base + 130#64 + BitVec.ofInt 64 (135) = base + 265#64
      rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_42 s live nextLive
    have edge := pc
    refine ⟨43, ?_⟩
    rw [edge,atPC]
    change base + 136#64 + BitVec.ofInt 64 (4) = base + 140#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_43 s live nextLive
    have edge := pc
    refine ⟨44, ?_⟩
    rw [edge,atPC]
    change base + 140#64 + BitVec.ofInt 64 (5) = base + 145#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_44 s live nextLive
    have edge := pc
    refine ⟨45, ?_⟩
    rw [edge,atPC]
    change base + 145#64 + BitVec.ofInt 64 (5) = base + 150#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_45 s live nextLive
    rcases pc with edge | edge
    · refine ⟨46, ?_⟩
      rw [edge,atPC]
      change base + 150#64 + BitVec.ofInt 64 (2) = base + 152#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨53, ?_⟩
      rw [edge,atPC]
      change base + 150#64 + BitVec.ofInt 64 (37) = base + 187#64
      rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_46 s live nextLive
    have edge := pc
    refine ⟨47, ?_⟩
    rw [edge,atPC]
    change base + 152#64 + BitVec.ofInt 64 (6) = base + 158#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_47 s live nextLive
    have edge := pc
    refine ⟨48, ?_⟩
    rw [edge,atPC]
    change base + 158#64 + BitVec.ofInt 64 (8) = base + 166#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_48 s live nextLive
    have edge := pc
    refine ⟨49, ?_⟩
    rw [edge,atPC]
    change base + 166#64 + BitVec.ofInt 64 (4) = base + 170#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_49 s live nextLive
    have edge := pc
    refine ⟨50, ?_⟩
    rw [edge,atPC]
    change base + 170#64 + BitVec.ofInt 64 (5) = base + 175#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_51 s live nextLive
    have edge := pc
    refine ⟨52, ?_⟩
    rw [edge,atPC]
    change base + 180#64 + BitVec.ofInt 64 (5) = base + 185#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_52 s live nextLive
    have edge := pc
    refine ⟨44, ?_⟩
    rw [edge,atPC]
    change base + 185#64 + BitVec.ofInt 64 (-40) = base + 145#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_53 s live nextLive
    have edge := pc
    refine ⟨54, ?_⟩
    rw [edge,atPC]
    change base + 187#64 + BitVec.ofInt 64 (4) = base + 191#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_54 s live nextLive
    have edge := pc
    refine ⟨55, ?_⟩
    rw [edge,atPC]
    change base + 191#64 + BitVec.ofInt 64 (4) = base + 195#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_55 s live nextLive
    have edge := pc
    refine ⟨56, ?_⟩
    rw [edge,atPC]
    change base + 195#64 + BitVec.ofInt 64 (7) = base + 202#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_56 s live nextLive
    have edge := pc
    refine ⟨57, ?_⟩
    rw [edge,atPC]
    change base + 202#64 + BitVec.ofInt 64 (4) = base + 206#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_57 s live nextLive
    have edge := pc
    refine ⟨58, ?_⟩
    rw [edge,atPC]
    change base + 206#64 + BitVec.ofInt 64 (8) = base + 214#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_58 s live nextLive
    have edge := pc
    refine ⟨59, ?_⟩
    rw [edge,atPC]
    change base + 214#64 + BitVec.ofInt 64 (5) = base + 219#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_59 s live nextLive
    have edge := pc
    refine ⟨60, ?_⟩
    rw [edge,atPC]
    change base + 219#64 + BitVec.ofInt 64 (3) = base + 222#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_60 s live nextLive
    have edge := pc
    refine ⟨61, ?_⟩
    rw [edge,atPC]
    change base + 222#64 + BitVec.ofInt 64 (4) = base + 226#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_61 s live nextLive
    have edge := pc
    refine ⟨62, ?_⟩
    rw [edge,atPC]
    change base + 226#64 + BitVec.ofInt 64 (4) = base + 230#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_62 s live nextLive
    have edge := pc
    refine ⟨63, ?_⟩
    rw [edge,atPC]
    change base + 230#64 + BitVec.ofInt 64 (3) = base + 233#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_63 s live nextLive
    have edge := pc
    refine ⟨64, ?_⟩
    rw [edge,atPC]
    change base + 233#64 + BitVec.ofInt 64 (3) = base + 236#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_65 s live nextLive
    have edge := pc
    refine ⟨66, ?_⟩
    rw [edge,atPC]
    change base + 241#64 + BitVec.ofInt 64 (5) = base + 246#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_66 s live nextLive
    have edge := pc
    refine ⟨67, ?_⟩
    rw [edge,atPC]
    change base + 246#64 + BitVec.ofInt 64 (4) = base + 250#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_67 s live nextLive
    have edge := pc
    refine ⟨68, ?_⟩
    rw [edge,atPC]
    change base + 250#64 + BitVec.ofInt 64 (3) = base + 253#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_68 s live nextLive
    have edge := pc
    refine ⟨69, ?_⟩
    rw [edge,atPC]
    change base + 253#64 + BitVec.ofInt 64 (3) = base + 256#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_70 s live nextLive
    have edge := pc
    refine ⟨71, ?_⟩
    rw [edge,atPC]
    change base + 261#64 + BitVec.ofInt 64 (2) = base + 263#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_71 s live nextLive
    have edge := pc
    refine ⟨73, ?_⟩
    rw [edge,atPC]
    change base + 263#64 + BitVec.ofInt 64 (7) = base + 270#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_72 s live nextLive
    have edge := pc
    refine ⟨73, ?_⟩
    rw [edge,atPC]
    change base + 265#64 + BitVec.ofInt 64 (5) = base + 270#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_73 s live nextLive
    have edge := pc
    refine ⟨74, ?_⟩
    rw [edge,atPC]
    change base + 270#64 + BitVec.ofInt 64 (4) = base + 274#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_74 s live nextLive
    have edge := pc
    refine ⟨75, ?_⟩
    rw [edge,atPC]
    change base + 274#64 + BitVec.ofInt 64 (2) = base + 276#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_75 s live nextLive
    have edge := pc
    refine ⟨76, ?_⟩
    rw [edge,atPC]
    change base + 276#64 + BitVec.ofInt 64 (2) = base + 278#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_76 s live nextLive
    have edge := pc
    refine ⟨77, ?_⟩
    rw [edge,atPC]
    change base + 278#64 + BitVec.ofInt 64 (2) = base + 280#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_77 s live nextLive
    have edge := pc
    refine ⟨78, ?_⟩
    rw [edge,atPC]
    change base + 280#64 + BitVec.ofInt 64 (2) = base + 282#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_78 s live nextLive
    have edge := pc
    refine ⟨79, ?_⟩
    rw [edge,atPC]
    change base + 282#64 + BitVec.ofInt 64 (1) = base + 283#64
    rw [BitVec.add_assoc]; rfl
  · have pc := entry_site_pc_79 s live nextLive
    have edge := pc
    refine ⟨80, ?_⟩
    rw [edge,atPC]
    change base + 283#64 + BitVec.ofInt 64 (1) = base + 284#64
    rw [BitVec.add_assoc]; rfl

end Discv5.SetEndpoint.X86_64
