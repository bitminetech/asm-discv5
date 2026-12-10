import Proofs.Discv5SetEndpointX86_64EntryStackPC

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option Elab.async false

def wrapperDepth (i : Site) : Nat :=
  if i.val ≤ 6 then 8*i.val else if i.val ≤ 52 then 72 else 8*(59-i.val)

theorem wrapper_site_injective {base : Address} {i j : Site} (same : sitePC base i = sitePC base j) : i = j := by
  have difference := congrArg (fun a : Address => a-base) same
  simp only [sitePC,BitVec.add_comm base,BitVec.add_sub_cancel] at difference
  have distinct : ∀ i j : Site, BitVec.ofNat 64 offsets[i.val]! = BitVec.ofNat 64 offsets[j.val]! → i = j := by decide +kernel
  exact distinct i j difference

private theorem wrapper_transition_0 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (0 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (0 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (0 : Site)))
    (nextPC : (step (instructionAt (0 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (0 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_0 s live nextLive
  have sp := wrapper_site_stack_0 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (1 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 0#64 + BitVec.ofInt 64 (1) = base + 1#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 0#64 - 8#64 = initial.regs.rsp - 8#64
  bv_decide

private theorem wrapper_transition_1 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (1 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (1 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (1 : Site)))
    (nextPC : (step (instructionAt (1 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (1 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_1 s live nextLive
  have sp := wrapper_site_stack_1 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (2 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 1#64 + BitVec.ofInt 64 (1) = base + 2#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 8#64 - 8#64 = initial.regs.rsp - 16#64
  bv_decide

private theorem wrapper_transition_2 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (2 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (2 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (2 : Site)))
    (nextPC : (step (instructionAt (2 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (2 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_2 s live nextLive
  have sp := wrapper_site_stack_2 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (3 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 2#64 + BitVec.ofInt 64 (2) = base + 4#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 16#64 - 8#64 = initial.regs.rsp - 24#64
  bv_decide

private theorem wrapper_transition_3 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (3 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (3 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (3 : Site)))
    (nextPC : (step (instructionAt (3 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (3 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_3 s live nextLive
  have sp := wrapper_site_stack_3 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (4 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 4#64 + BitVec.ofInt 64 (2) = base + 6#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 24#64 - 8#64 = initial.regs.rsp - 32#64
  bv_decide

private theorem wrapper_transition_4 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (4 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (4 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (4 : Site)))
    (nextPC : (step (instructionAt (4 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (4 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_4 s live nextLive
  have sp := wrapper_site_stack_4 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (5 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 6#64 + BitVec.ofInt 64 (2) = base + 8#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 32#64 - 8#64 = initial.regs.rsp - 40#64
  bv_decide

private theorem wrapper_transition_5 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (5 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (5 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (5 : Site)))
    (nextPC : (step (instructionAt (5 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (5 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_5 s live nextLive
  have sp := wrapper_site_stack_5 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (6 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 8#64 + BitVec.ofInt 64 (2) = base + 10#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 40#64 - 8#64 = initial.regs.rsp - 48#64
  bv_decide

private theorem wrapper_transition_6 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (6 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (6 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (6 : Site)))
    (nextPC : (step (instructionAt (6 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (6 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_6 s live nextLive
  have sp := wrapper_site_stack_6 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (7 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 10#64 + BitVec.ofInt 64 (4) = base + 14#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 48#64 - 24#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_7 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (7 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (7 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (7 : Site)))
    (nextPC : (step (instructionAt (7 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (7 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_7 s live nextLive
  have sp := wrapper_interior_rsp live (7 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (8 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 14#64 + BitVec.ofInt 64 (3) = base + 17#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_8 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (8 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (8 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (8 : Site)))
    (nextPC : (step (instructionAt (8 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (8 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_8 s live nextLive
  have sp := wrapper_interior_rsp live (8 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (9 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 17#64 + BitVec.ofInt 64 (3) = base + 20#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_9 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (9 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (9 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (9 : Site)))
    (nextPC : (step (instructionAt (9 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (9 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_9 s live nextLive
  have sp := wrapper_interior_rsp live (9 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (10 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 20#64 + BitVec.ofInt 64 (3) = base + 23#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_10 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (10 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (10 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (10 : Site)))
    (nextPC : (step (instructionAt (10 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (10 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_10 s live nextLive
  have sp := wrapper_interior_rsp live (10 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (11 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 23#64 + BitVec.ofInt 64 (4) = base + 27#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_11 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (11 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (11 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (11 : Site)))
    (nextPC : (step (instructionAt (11 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (11 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_11 s live nextLive
  have sp := wrapper_interior_rsp live (11 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (12 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 27#64 + BitVec.ofInt 64 (4) = base + 31#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_12 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (12 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (12 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (12 : Site)))
    (nextPC : (step (instructionAt (12 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (12 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_12 s live nextLive
  have sp := wrapper_interior_rsp live (12 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases pc with edge | edge
  · have dest : sitePC base j = sitePC base (13 : Site) := by
      rw [← nextPC,edge,atPC]
      change base + 31#64 + BitVec.ofInt 64 (2) = base + 33#64
      bv_decide
    have same := wrapper_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : sitePC base j = sitePC base (23 : Site) := by
      rw [← nextPC,edge,atPC]
      change base + 31#64 + BitVec.ofInt 64 (50) = base + 81#64
      bv_decide
    have same := wrapper_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem wrapper_transition_13 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (13 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (13 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (13 : Site)))
    (nextPC : (step (instructionAt (13 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (13 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_13 s live nextLive
  have sp := wrapper_interior_rsp live (13 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (14 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 33#64 + BitVec.ofInt 64 (3) = base + 36#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_14 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (14 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (14 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (14 : Site)))
    (nextPC : (step (instructionAt (14 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (14 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_14 s live nextLive
  have sp := wrapper_interior_rsp live (14 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (15 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 36#64 + BitVec.ofInt 64 (7) = base + 43#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_15 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (15 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (15 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (15 : Site)))
    (nextPC : (step (instructionAt (15 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (15 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_15 s live nextLive
  have sp := wrapper_interior_rsp live (15 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (16 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 43#64 + BitVec.ofInt 64 (5) = base + 48#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_16 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (16 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (16 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (16 : Site)))
    (nextPC : (step (instructionAt (16 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (16 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_16 s live nextLive
  have sp := wrapper_interior_rsp live (16 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (17 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 48#64 + BitVec.ofInt 64 (4) = base + 52#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_17 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (17 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (17 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (17 : Site)))
    (nextPC : (step (instructionAt (17 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (17 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_17 s live nextLive
  have sp := wrapper_interior_rsp live (17 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (18 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 52#64 + BitVec.ofInt 64 (6) = base + 58#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_19 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (19 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (19 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (19 : Site)))
    (nextPC : (step (instructionAt (19 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (19 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_19 s live nextLive
  have sp := wrapper_interior_rsp live (19 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (20 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 63#64 + BitVec.ofInt 64 (3) = base + 66#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_20 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (20 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (20 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (20 : Site)))
    (nextPC : (step (instructionAt (20 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (20 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_20 s live nextLive
  have sp := wrapper_interior_rsp live (20 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (21 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 66#64 + BitVec.ofInt 64 (7) = base + 73#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_21 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (21 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (21 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (21 : Site)))
    (nextPC : (step (instructionAt (21 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (21 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_21 s live nextLive
  have sp := wrapper_interior_rsp live (21 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (22 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 73#64 + BitVec.ofInt 64 (6) = base + 79#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_22 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (22 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (22 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (22 : Site)))
    (nextPC : (step (instructionAt (22 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (22 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_22 s live nextLive
  have sp := wrapper_interior_rsp live (22 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (34 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 79#64 + BitVec.ofInt 64 (54) = base + 133#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_23 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (23 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (23 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (23 : Site)))
    (nextPC : (step (instructionAt (23 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (23 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_23 s live nextLive
  have sp := wrapper_interior_rsp live (23 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (24 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 81#64 + BitVec.ofInt 64 (4) = base + 85#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_24 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (24 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (24 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (24 : Site)))
    (nextPC : (step (instructionAt (24 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (24 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_24 s live nextLive
  have sp := wrapper_interior_rsp live (24 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases pc with edge | edge
  · have dest : sitePC base j = sitePC base (25 : Site) := by
      rw [← nextPC,edge,atPC]
      change base + 85#64 + BitVec.ofInt 64 (2) = base + 87#64
      bv_decide
    have same := wrapper_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : sitePC base j = sitePC base (51 : Site) := by
      rw [← nextPC,edge,atPC]
      change base + 85#64 + BitVec.ofInt 64 (113) = base + 198#64
      bv_decide
    have same := wrapper_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem wrapper_transition_25 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (25 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (25 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (25 : Site)))
    (nextPC : (step (instructionAt (25 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (25 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_25 s live nextLive
  have sp := wrapper_interior_rsp live (25 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (26 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 87#64 + BitVec.ofInt 64 (3) = base + 90#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_26 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (26 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (26 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (26 : Site)))
    (nextPC : (step (instructionAt (26 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (26 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_26 s live nextLive
  have sp := wrapper_interior_rsp live (26 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (27 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 90#64 + BitVec.ofInt 64 (7) = base + 97#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_27 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (27 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (27 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (27 : Site)))
    (nextPC : (step (instructionAt (27 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (27 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_27 s live nextLive
  have sp := wrapper_interior_rsp live (27 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (28 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 97#64 + BitVec.ofInt 64 (5) = base + 102#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_28 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (28 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (28 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (28 : Site)))
    (nextPC : (step (instructionAt (28 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (28 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_28 s live nextLive
  have sp := wrapper_interior_rsp live (28 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (29 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 102#64 + BitVec.ofInt 64 (4) = base + 106#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_29 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (29 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (29 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (29 : Site)))
    (nextPC : (step (instructionAt (29 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (29 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_29 s live nextLive
  have sp := wrapper_interior_rsp live (29 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (30 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 106#64 + BitVec.ofInt 64 (6) = base + 112#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_31 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (31 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (31 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (31 : Site)))
    (nextPC : (step (instructionAt (31 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (31 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_31 s live nextLive
  have sp := wrapper_interior_rsp live (31 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (32 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 117#64 + BitVec.ofInt 64 (3) = base + 120#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_32 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (32 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (32 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (32 : Site)))
    (nextPC : (step (instructionAt (32 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (32 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_32 s live nextLive
  have sp := wrapper_interior_rsp live (32 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (33 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 120#64 + BitVec.ofInt 64 (7) = base + 127#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_33 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (33 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (33 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (33 : Site)))
    (nextPC : (step (instructionAt (33 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (33 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_33 s live nextLive
  have sp := wrapper_interior_rsp live (33 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (34 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 127#64 + BitVec.ofInt 64 (6) = base + 133#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_34 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (34 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (34 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (34 : Site)))
    (nextPC : (step (instructionAt (34 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (34 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_34 s live nextLive
  have sp := wrapper_interior_rsp live (34 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (35 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 133#64 + BitVec.ofInt 64 (4) = base + 137#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_35 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (35 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (35 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (35 : Site)))
    (nextPC : (step (instructionAt (35 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (35 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_35 s live nextLive
  have sp := wrapper_interior_rsp live (35 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (36 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 137#64 + BitVec.ofInt 64 (3) = base + 140#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_36 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (36 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (36 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (36 : Site)))
    (nextPC : (step (instructionAt (36 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (36 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_36 s live nextLive
  have sp := wrapper_interior_rsp live (36 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases pc with edge | edge
  · have dest : sitePC base j = sitePC base (37 : Site) := by
      rw [← nextPC,edge,atPC]
      change base + 140#64 + BitVec.ofInt 64 (2) = base + 142#64
      bv_decide
    have same := wrapper_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : sitePC base j = sitePC base (51 : Site) := by
      rw [← nextPC,edge,atPC]
      change base + 140#64 + BitVec.ofInt 64 (58) = base + 198#64
      bv_decide
    have same := wrapper_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem wrapper_transition_37 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (37 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (37 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (37 : Site)))
    (nextPC : (step (instructionAt (37 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (37 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_37 s live nextLive
  have sp := wrapper_interior_rsp live (37 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (38 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 142#64 + BitVec.ofInt 64 (6) = base + 148#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_38 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (38 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (38 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (38 : Site)))
    (nextPC : (step (instructionAt (38 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (38 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_38 s live nextLive
  have sp := wrapper_interior_rsp live (38 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (39 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 148#64 + BitVec.ofInt 64 (5) = base + 153#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_39 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (39 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (39 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (39 : Site)))
    (nextPC : (step (instructionAt (39 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (39 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_39 s live nextLive
  have sp := wrapper_interior_rsp live (39 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (40 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 153#64 + BitVec.ofInt 64 (7) = base + 160#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_40 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (40 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (40 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (40 : Site)))
    (nextPC : (step (instructionAt (40 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (40 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_40 s live nextLive
  have sp := wrapper_interior_rsp live (40 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (41 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 160#64 + BitVec.ofInt 64 (4) = base + 164#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_41 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (41 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (41 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (41 : Site)))
    (nextPC : (step (instructionAt (41 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (41 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_41 s live nextLive
  have sp := wrapper_interior_rsp live (41 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (42 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 164#64 + BitVec.ofInt 64 (3) = base + 167#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_42 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (42 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (42 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (42 : Site)))
    (nextPC : (step (instructionAt (42 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (42 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_42 s live nextLive
  have sp := wrapper_interior_rsp live (42 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (43 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 167#64 + BitVec.ofInt 64 (3) = base + 170#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_44 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (44 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (44 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (44 : Site)))
    (nextPC : (step (instructionAt (44 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (44 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_44 s live nextLive
  have sp := wrapper_interior_rsp live (44 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (45 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 175#64 + BitVec.ofInt 64 (3) = base + 178#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_45 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (45 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (45 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (45 : Site)))
    (nextPC : (step (instructionAt (45 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (45 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_45 s live nextLive
  have sp := wrapper_interior_rsp live (45 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (46 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 178#64 + BitVec.ofInt 64 (3) = base + 181#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_46 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (46 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (46 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (46 : Site)))
    (nextPC : (step (instructionAt (46 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (46 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_46 s live nextLive
  have sp := wrapper_interior_rsp live (46 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (47 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 181#64 + BitVec.ofInt 64 (3) = base + 184#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_47 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (47 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (47 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (47 : Site)))
    (nextPC : (step (instructionAt (47 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (47 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_47 s live nextLive
  have sp := wrapper_interior_rsp live (47 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (48 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 184#64 + BitVec.ofInt 64 (3) = base + 187#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_48 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (48 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (48 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (48 : Site)))
    (nextPC : (step (instructionAt (48 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (48 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_48 s live nextLive
  have sp := wrapper_interior_rsp live (48 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (49 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 187#64 + BitVec.ofInt 64 (3) = base + 190#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_50 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (50 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (50 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (50 : Site)))
    (nextPC : (step (instructionAt (50 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (50 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_50 s live nextLive
  have sp := wrapper_interior_rsp live (50 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (51 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 195#64 + BitVec.ofInt 64 (3) = base + 198#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_51 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (51 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (51 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (51 : Site)))
    (nextPC : (step (instructionAt (51 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (51 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_51 s live nextLive
  have sp := wrapper_interior_rsp live (51 : Site) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have edge := pc
  have dest : sitePC base j = sitePC base (52 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 198#64 + BitVec.ofInt 64 (3) = base + 201#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem wrapper_transition_52 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (52 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (52 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (52 : Site)))
    (nextPC : (step (instructionAt (52 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (52 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_52 s live nextLive
  have sp := wrapper_site_stack_52 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (53 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 201#64 + BitVec.ofInt 64 (4) = base + 205#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 + 24#64 = initial.regs.rsp - 48#64
  bv_decide

private theorem wrapper_transition_53 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (53 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (53 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (53 : Site)))
    (nextPC : (step (instructionAt (53 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (53 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_53 s live nextLive
  have sp := wrapper_site_stack_53 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (54 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 205#64 + BitVec.ofInt 64 (2) = base + 207#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 48#64 + 8#64 = initial.regs.rsp - 40#64
  bv_decide

private theorem wrapper_transition_54 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (54 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (54 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (54 : Site)))
    (nextPC : (step (instructionAt (54 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (54 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_54 s live nextLive
  have sp := wrapper_site_stack_54 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (55 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 207#64 + BitVec.ofInt 64 (2) = base + 209#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 40#64 + 8#64 = initial.regs.rsp - 32#64
  bv_decide

private theorem wrapper_transition_55 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (55 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (55 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (55 : Site)))
    (nextPC : (step (instructionAt (55 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (55 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_55 s live nextLive
  have sp := wrapper_site_stack_55 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (56 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 209#64 + BitVec.ofInt 64 (2) = base + 211#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 32#64 + 8#64 = initial.regs.rsp - 24#64
  bv_decide

private theorem wrapper_transition_56 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (56 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (56 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (56 : Site)))
    (nextPC : (step (instructionAt (56 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (56 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_56 s live nextLive
  have sp := wrapper_site_stack_56 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (57 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 211#64 + BitVec.ofInt 64 (2) = base + 213#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 24#64 + 8#64 = initial.regs.rsp - 16#64
  bv_decide

private theorem wrapper_transition_57 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (57 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (57 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (57 : Site)))
    (nextPC : (step (instructionAt (57 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (57 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_57 s live nextLive
  have sp := wrapper_site_stack_57 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (58 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 213#64 + BitVec.ofInt 64 (1) = base + 214#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 16#64 + 8#64 = initial.regs.rsp - 8#64
  bv_decide

private theorem wrapper_transition_58 {base : Address} {initial s : Cpu} {j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt (58 : Site)) s).ms = none)
    (atPC : s.rip = sitePC base (58 : Site))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth (58 : Site)))
    (nextPC : (step (instructionAt (58 : Site)) s).rip = sitePC base j) :
    (step (instructionAt (58 : Site)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have pc := wrapper_site_pc_58 s live nextLive
  have sp := wrapper_site_stack_58 s live nextLive
  have edge := pc
  have dest : sitePC base j = sitePC base (59 : Site) := by
    rw [← nextPC,edge,atPC]
    change base + 214#64 + BitVec.ofInt 64 (1) = base + 215#64
    bv_decide
  have same := wrapper_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 8#64 + 8#64 = initial.regs.rsp - 0#64
  bv_decide


def wrapperOrdinarySites : List Site := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,24,25,26,27,28,29,31,32,33,34,35,36,37,38,39,40,41,42,44,45,46,47,48,50,51,52,53,54,55,56,57,58]
theorem wrapper_ordinary_member : ∀ i : Site, i.val ≠ 18 → i.val ≠ 30 → i.val ≠ 43 → i.val ≠ 49 → i.val ≠ 59 → i ∈ wrapperOrdinarySites := by decide +kernel

theorem wrapper_transition {base : Address} {initial s : Cpu} {i j : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt i) s).ms = none)
    (atPC : s.rip = sitePC base i)
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth i))
    (nextPC : (step (instructionAt i) s).rip = sitePC base j)
    (a : i.val ≠ 18) (b : i.val ≠ 30) (c : i.val ≠ 43) (d : i.val ≠ 49) (e : i.val ≠ 59) :
    (step (instructionAt i) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth j) := by
  have member := wrapper_ordinary_member i a b c d e
  simp only [wrapperOrdinarySites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact wrapper_transition_0 live nextLive atPC atSP nextPC
  · exact wrapper_transition_1 live nextLive atPC atSP nextPC
  · exact wrapper_transition_2 live nextLive atPC atSP nextPC
  · exact wrapper_transition_3 live nextLive atPC atSP nextPC
  · exact wrapper_transition_4 live nextLive atPC atSP nextPC
  · exact wrapper_transition_5 live nextLive atPC atSP nextPC
  · exact wrapper_transition_6 live nextLive atPC atSP nextPC
  · exact wrapper_transition_7 live nextLive atPC atSP nextPC
  · exact wrapper_transition_8 live nextLive atPC atSP nextPC
  · exact wrapper_transition_9 live nextLive atPC atSP nextPC
  · exact wrapper_transition_10 live nextLive atPC atSP nextPC
  · exact wrapper_transition_11 live nextLive atPC atSP nextPC
  · exact wrapper_transition_12 live nextLive atPC atSP nextPC
  · exact wrapper_transition_13 live nextLive atPC atSP nextPC
  · exact wrapper_transition_14 live nextLive atPC atSP nextPC
  · exact wrapper_transition_15 live nextLive atPC atSP nextPC
  · exact wrapper_transition_16 live nextLive atPC atSP nextPC
  · exact wrapper_transition_17 live nextLive atPC atSP nextPC
  · exact wrapper_transition_19 live nextLive atPC atSP nextPC
  · exact wrapper_transition_20 live nextLive atPC atSP nextPC
  · exact wrapper_transition_21 live nextLive atPC atSP nextPC
  · exact wrapper_transition_22 live nextLive atPC atSP nextPC
  · exact wrapper_transition_23 live nextLive atPC atSP nextPC
  · exact wrapper_transition_24 live nextLive atPC atSP nextPC
  · exact wrapper_transition_25 live nextLive atPC atSP nextPC
  · exact wrapper_transition_26 live nextLive atPC atSP nextPC
  · exact wrapper_transition_27 live nextLive atPC atSP nextPC
  · exact wrapper_transition_28 live nextLive atPC atSP nextPC
  · exact wrapper_transition_29 live nextLive atPC atSP nextPC
  · exact wrapper_transition_31 live nextLive atPC atSP nextPC
  · exact wrapper_transition_32 live nextLive atPC atSP nextPC
  · exact wrapper_transition_33 live nextLive atPC atSP nextPC
  · exact wrapper_transition_34 live nextLive atPC atSP nextPC
  · exact wrapper_transition_35 live nextLive atPC atSP nextPC
  · exact wrapper_transition_36 live nextLive atPC atSP nextPC
  · exact wrapper_transition_37 live nextLive atPC atSP nextPC
  · exact wrapper_transition_38 live nextLive atPC atSP nextPC
  · exact wrapper_transition_39 live nextLive atPC atSP nextPC
  · exact wrapper_transition_40 live nextLive atPC atSP nextPC
  · exact wrapper_transition_41 live nextLive atPC atSP nextPC
  · exact wrapper_transition_42 live nextLive atPC atSP nextPC
  · exact wrapper_transition_44 live nextLive atPC atSP nextPC
  · exact wrapper_transition_45 live nextLive atPC atSP nextPC
  · exact wrapper_transition_46 live nextLive atPC atSP nextPC
  · exact wrapper_transition_47 live nextLive atPC atSP nextPC
  · exact wrapper_transition_48 live nextLive atPC atSP nextPC
  · exact wrapper_transition_50 live nextLive atPC atSP nextPC
  · exact wrapper_transition_51 live nextLive atPC atSP nextPC
  · exact wrapper_transition_52 live nextLive atPC atSP nextPC
  · exact wrapper_transition_53 live nextLive atPC atSP nextPC
  · exact wrapper_transition_54 live nextLive atPC atSP nextPC
  · exact wrapper_transition_55 live nextLive atPC atSP nextPC
  · exact wrapper_transition_56 live nextLive atPC atSP nextPC
  · exact wrapper_transition_57 live nextLive atPC atSP nextPC
  · exact wrapper_transition_58 live nextLive atPC atSP nextPC

end Discv5.SetEndpoint.X86_64
