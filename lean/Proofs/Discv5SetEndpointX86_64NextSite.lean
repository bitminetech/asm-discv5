import Proofs.Discv5SetEndpointX86_64EntryNextSite

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option Elab.async false

theorem wrapper_ordinary_next_site {base : Val} {s : Cpu} {i : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt i) s).ms = none)
    (atPC : s.rip = sitePC base i)
    (a : i.val ≠ 18) (b : i.val ≠ 30) (c : i.val ≠ 43) (d : i.val ≠ 49) (e : i.val ≠ 59) :
    ∃ j : Site, (step (instructionAt i) s).rip = sitePC base j := by
  have member := wrapper_ordinary_member i a b c d e
  simp only [wrapperOrdinarySites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have pc := wrapper_site_pc_0 s live nextLive
    have edge := pc
    refine ⟨1, ?_⟩
    rw [edge,atPC]
    change base + 0#64 + BitVec.ofInt 64 (1) = base + 1#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_1 s live nextLive
    have edge := pc
    refine ⟨2, ?_⟩
    rw [edge,atPC]
    change base + 1#64 + BitVec.ofInt 64 (1) = base + 2#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_2 s live nextLive
    have edge := pc
    refine ⟨3, ?_⟩
    rw [edge,atPC]
    change base + 2#64 + BitVec.ofInt 64 (2) = base + 4#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_3 s live nextLive
    have edge := pc
    refine ⟨4, ?_⟩
    rw [edge,atPC]
    change base + 4#64 + BitVec.ofInt 64 (2) = base + 6#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_4 s live nextLive
    have edge := pc
    refine ⟨5, ?_⟩
    rw [edge,atPC]
    change base + 6#64 + BitVec.ofInt 64 (2) = base + 8#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_5 s live nextLive
    have edge := pc
    refine ⟨6, ?_⟩
    rw [edge,atPC]
    change base + 8#64 + BitVec.ofInt 64 (2) = base + 10#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_6 s live nextLive
    have edge := pc
    refine ⟨7, ?_⟩
    rw [edge,atPC]
    change base + 10#64 + BitVec.ofInt 64 (4) = base + 14#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_7 s live nextLive
    have edge := pc
    refine ⟨8, ?_⟩
    rw [edge,atPC]
    change base + 14#64 + BitVec.ofInt 64 (3) = base + 17#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_8 s live nextLive
    have edge := pc
    refine ⟨9, ?_⟩
    rw [edge,atPC]
    change base + 17#64 + BitVec.ofInt 64 (3) = base + 20#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_9 s live nextLive
    have edge := pc
    refine ⟨10, ?_⟩
    rw [edge,atPC]
    change base + 20#64 + BitVec.ofInt 64 (3) = base + 23#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_10 s live nextLive
    have edge := pc
    refine ⟨11, ?_⟩
    rw [edge,atPC]
    change base + 23#64 + BitVec.ofInt 64 (4) = base + 27#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_11 s live nextLive
    have edge := pc
    refine ⟨12, ?_⟩
    rw [edge,atPC]
    change base + 27#64 + BitVec.ofInt 64 (4) = base + 31#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_12 s live nextLive
    rcases pc with edge | edge
    · refine ⟨13, ?_⟩
      rw [edge,atPC]
      change base + 31#64 + BitVec.ofInt 64 (2) = base + 33#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨23, ?_⟩
      rw [edge,atPC]
      change base + 31#64 + BitVec.ofInt 64 (50) = base + 81#64
      rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_13 s live nextLive
    have edge := pc
    refine ⟨14, ?_⟩
    rw [edge,atPC]
    change base + 33#64 + BitVec.ofInt 64 (3) = base + 36#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_14 s live nextLive
    have edge := pc
    refine ⟨15, ?_⟩
    rw [edge,atPC]
    change base + 36#64 + BitVec.ofInt 64 (7) = base + 43#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_15 s live nextLive
    have edge := pc
    refine ⟨16, ?_⟩
    rw [edge,atPC]
    change base + 43#64 + BitVec.ofInt 64 (5) = base + 48#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_16 s live nextLive
    have edge := pc
    refine ⟨17, ?_⟩
    rw [edge,atPC]
    change base + 48#64 + BitVec.ofInt 64 (4) = base + 52#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_17 s live nextLive
    have edge := pc
    refine ⟨18, ?_⟩
    rw [edge,atPC]
    change base + 52#64 + BitVec.ofInt 64 (6) = base + 58#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_19 s live nextLive
    have edge := pc
    refine ⟨20, ?_⟩
    rw [edge,atPC]
    change base + 63#64 + BitVec.ofInt 64 (3) = base + 66#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_20 s live nextLive
    have edge := pc
    refine ⟨21, ?_⟩
    rw [edge,atPC]
    change base + 66#64 + BitVec.ofInt 64 (7) = base + 73#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_21 s live nextLive
    have edge := pc
    refine ⟨22, ?_⟩
    rw [edge,atPC]
    change base + 73#64 + BitVec.ofInt 64 (6) = base + 79#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_22 s live nextLive
    have edge := pc
    refine ⟨34, ?_⟩
    rw [edge,atPC]
    change base + 79#64 + BitVec.ofInt 64 (54) = base + 133#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_23 s live nextLive
    have edge := pc
    refine ⟨24, ?_⟩
    rw [edge,atPC]
    change base + 81#64 + BitVec.ofInt 64 (4) = base + 85#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_24 s live nextLive
    rcases pc with edge | edge
    · refine ⟨25, ?_⟩
      rw [edge,atPC]
      change base + 85#64 + BitVec.ofInt 64 (2) = base + 87#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨51, ?_⟩
      rw [edge,atPC]
      change base + 85#64 + BitVec.ofInt 64 (113) = base + 198#64
      rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_25 s live nextLive
    have edge := pc
    refine ⟨26, ?_⟩
    rw [edge,atPC]
    change base + 87#64 + BitVec.ofInt 64 (3) = base + 90#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_26 s live nextLive
    have edge := pc
    refine ⟨27, ?_⟩
    rw [edge,atPC]
    change base + 90#64 + BitVec.ofInt 64 (7) = base + 97#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_27 s live nextLive
    have edge := pc
    refine ⟨28, ?_⟩
    rw [edge,atPC]
    change base + 97#64 + BitVec.ofInt 64 (5) = base + 102#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_28 s live nextLive
    have edge := pc
    refine ⟨29, ?_⟩
    rw [edge,atPC]
    change base + 102#64 + BitVec.ofInt 64 (4) = base + 106#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_29 s live nextLive
    have edge := pc
    refine ⟨30, ?_⟩
    rw [edge,atPC]
    change base + 106#64 + BitVec.ofInt 64 (6) = base + 112#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_31 s live nextLive
    have edge := pc
    refine ⟨32, ?_⟩
    rw [edge,atPC]
    change base + 117#64 + BitVec.ofInt 64 (3) = base + 120#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_32 s live nextLive
    have edge := pc
    refine ⟨33, ?_⟩
    rw [edge,atPC]
    change base + 120#64 + BitVec.ofInt 64 (7) = base + 127#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_33 s live nextLive
    have edge := pc
    refine ⟨34, ?_⟩
    rw [edge,atPC]
    change base + 127#64 + BitVec.ofInt 64 (6) = base + 133#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_34 s live nextLive
    have edge := pc
    refine ⟨35, ?_⟩
    rw [edge,atPC]
    change base + 133#64 + BitVec.ofInt 64 (4) = base + 137#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_35 s live nextLive
    have edge := pc
    refine ⟨36, ?_⟩
    rw [edge,atPC]
    change base + 137#64 + BitVec.ofInt 64 (3) = base + 140#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_36 s live nextLive
    rcases pc with edge | edge
    · refine ⟨37, ?_⟩
      rw [edge,atPC]
      change base + 140#64 + BitVec.ofInt 64 (2) = base + 142#64
      rw [BitVec.add_assoc]; rfl
    · refine ⟨51, ?_⟩
      rw [edge,atPC]
      change base + 140#64 + BitVec.ofInt 64 (58) = base + 198#64
      rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_37 s live nextLive
    have edge := pc
    refine ⟨38, ?_⟩
    rw [edge,atPC]
    change base + 142#64 + BitVec.ofInt 64 (6) = base + 148#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_38 s live nextLive
    have edge := pc
    refine ⟨39, ?_⟩
    rw [edge,atPC]
    change base + 148#64 + BitVec.ofInt 64 (5) = base + 153#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_39 s live nextLive
    have edge := pc
    refine ⟨40, ?_⟩
    rw [edge,atPC]
    change base + 153#64 + BitVec.ofInt 64 (7) = base + 160#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_40 s live nextLive
    have edge := pc
    refine ⟨41, ?_⟩
    rw [edge,atPC]
    change base + 160#64 + BitVec.ofInt 64 (4) = base + 164#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_41 s live nextLive
    have edge := pc
    refine ⟨42, ?_⟩
    rw [edge,atPC]
    change base + 164#64 + BitVec.ofInt 64 (3) = base + 167#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_42 s live nextLive
    have edge := pc
    refine ⟨43, ?_⟩
    rw [edge,atPC]
    change base + 167#64 + BitVec.ofInt 64 (3) = base + 170#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_44 s live nextLive
    have edge := pc
    refine ⟨45, ?_⟩
    rw [edge,atPC]
    change base + 175#64 + BitVec.ofInt 64 (3) = base + 178#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_45 s live nextLive
    have edge := pc
    refine ⟨46, ?_⟩
    rw [edge,atPC]
    change base + 178#64 + BitVec.ofInt 64 (3) = base + 181#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_46 s live nextLive
    have edge := pc
    refine ⟨47, ?_⟩
    rw [edge,atPC]
    change base + 181#64 + BitVec.ofInt 64 (3) = base + 184#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_47 s live nextLive
    have edge := pc
    refine ⟨48, ?_⟩
    rw [edge,atPC]
    change base + 184#64 + BitVec.ofInt 64 (3) = base + 187#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_48 s live nextLive
    have edge := pc
    refine ⟨49, ?_⟩
    rw [edge,atPC]
    change base + 187#64 + BitVec.ofInt 64 (3) = base + 190#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_50 s live nextLive
    have edge := pc
    refine ⟨51, ?_⟩
    rw [edge,atPC]
    change base + 195#64 + BitVec.ofInt 64 (3) = base + 198#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_51 s live nextLive
    have edge := pc
    refine ⟨52, ?_⟩
    rw [edge,atPC]
    change base + 198#64 + BitVec.ofInt 64 (3) = base + 201#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_52 s live nextLive
    have edge := pc
    refine ⟨53, ?_⟩
    rw [edge,atPC]
    change base + 201#64 + BitVec.ofInt 64 (4) = base + 205#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_53 s live nextLive
    have edge := pc
    refine ⟨54, ?_⟩
    rw [edge,atPC]
    change base + 205#64 + BitVec.ofInt 64 (2) = base + 207#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_54 s live nextLive
    have edge := pc
    refine ⟨55, ?_⟩
    rw [edge,atPC]
    change base + 207#64 + BitVec.ofInt 64 (2) = base + 209#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_55 s live nextLive
    have edge := pc
    refine ⟨56, ?_⟩
    rw [edge,atPC]
    change base + 209#64 + BitVec.ofInt 64 (2) = base + 211#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_56 s live nextLive
    have edge := pc
    refine ⟨57, ?_⟩
    rw [edge,atPC]
    change base + 211#64 + BitVec.ofInt 64 (2) = base + 213#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_57 s live nextLive
    have edge := pc
    refine ⟨58, ?_⟩
    rw [edge,atPC]
    change base + 213#64 + BitVec.ofInt 64 (1) = base + 214#64
    rw [BitVec.add_assoc]; rfl
  · have pc := wrapper_site_pc_58 s live nextLive
    have edge := pc
    refine ⟨59, ?_⟩
    rw [edge,atPC]
    change base + 214#64 + BitVec.ofInt 64 (1) = base + 215#64
    rw [BitVec.add_assoc]; rfl

end Discv5.SetEndpoint.X86_64
