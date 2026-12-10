import Proofs.Discv5SetEndpointX86_64StackTransition

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option Elab.async false

abbrev EntrySite := Discv5.EntrySet.X86_64.Site
abbrev entrySitePC := Discv5.EntrySet.X86_64.sitePC
abbrev entryInstruction := Discv5.EntrySet.X86_64.instructionAt

def entryDepth (i : EntrySite) : Nat :=
  if i.val ≤ 6 then 8*i.val else if i.val ≤ 73 then 72 else 8*(80-i.val)

theorem entry_site_injective {base : Address} {i j : EntrySite} (same : entrySitePC base i = entrySitePC base j) : i = j := by
  have difference := congrArg (fun a : Address => a-base) same
  simp only [entrySitePC,Discv5.EntrySet.X86_64.sitePC,BitVec.add_comm base,BitVec.add_sub_cancel] at difference
  have distinct : ∀ i j : EntrySite, BitVec.ofNat 64 Discv5.EntrySet.X86_64.offsets[i.val]! = BitVec.ofNat 64 Discv5.EntrySet.X86_64.offsets[j.val]! → i = j := by decide +kernel
  exact distinct i j difference

private theorem entry_transition_0 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (0 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (0 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (0 : EntrySite)))
    (nextPC : (step (entryInstruction (0 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (0 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_0 s live nextLive
  have sp := entry_site_stack_0 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (1 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 0#64 + BitVec.ofInt 64 (1) = base + 1#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 0#64 - 8#64 = initial.regs.rsp - 8#64
  bv_decide

private theorem entry_transition_1 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (1 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (1 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (1 : EntrySite)))
    (nextPC : (step (entryInstruction (1 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (1 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_1 s live nextLive
  have sp := entry_site_stack_1 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (2 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 1#64 + BitVec.ofInt 64 (1) = base + 2#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 8#64 - 8#64 = initial.regs.rsp - 16#64
  bv_decide

private theorem entry_transition_2 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (2 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (2 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (2 : EntrySite)))
    (nextPC : (step (entryInstruction (2 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (2 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_2 s live nextLive
  have sp := entry_site_stack_2 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (3 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 2#64 + BitVec.ofInt 64 (2) = base + 4#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 16#64 - 8#64 = initial.regs.rsp - 24#64
  bv_decide

private theorem entry_transition_3 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (3 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (3 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (3 : EntrySite)))
    (nextPC : (step (entryInstruction (3 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (3 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_3 s live nextLive
  have sp := entry_site_stack_3 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (4 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 4#64 + BitVec.ofInt 64 (2) = base + 6#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 24#64 - 8#64 = initial.regs.rsp - 32#64
  bv_decide

private theorem entry_transition_4 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (4 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (4 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (4 : EntrySite)))
    (nextPC : (step (entryInstruction (4 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (4 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_4 s live nextLive
  have sp := entry_site_stack_4 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (5 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 6#64 + BitVec.ofInt 64 (2) = base + 8#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 32#64 - 8#64 = initial.regs.rsp - 40#64
  bv_decide

private theorem entry_transition_5 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (5 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (5 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (5 : EntrySite)))
    (nextPC : (step (entryInstruction (5 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (5 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_5 s live nextLive
  have sp := entry_site_stack_5 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (6 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 8#64 + BitVec.ofInt 64 (2) = base + 10#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 40#64 - 8#64 = initial.regs.rsp - 48#64
  bv_decide

private theorem entry_transition_6 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (6 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (6 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (6 : EntrySite)))
    (nextPC : (step (entryInstruction (6 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (6 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_6 s live nextLive
  have sp := entry_site_stack_6 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (7 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 10#64 + BitVec.ofInt 64 (4) = base + 14#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 48#64 - 24#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_7 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (7 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (7 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (7 : EntrySite)))
    (nextPC : (step (entryInstruction (7 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (7 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_7 s live nextLive
  have sp := entry_site_stack_7 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (8 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 14#64 + BitVec.ofInt 64 (3) = base + 17#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_8 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (8 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (8 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (8 : EntrySite)))
    (nextPC : (step (entryInstruction (8 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (8 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_8 s live nextLive
  have sp := entry_site_stack_8 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (9 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 17#64 + BitVec.ofInt 64 (3) = base + 20#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_9 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (9 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (9 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (9 : EntrySite)))
    (nextPC : (step (entryInstruction (9 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (9 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_9 s live nextLive
  have sp := entry_site_stack_9 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (10 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 20#64 + BitVec.ofInt 64 (3) = base + 23#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_10 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (10 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (10 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (10 : EntrySite)))
    (nextPC : (step (entryInstruction (10 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (10 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_10 s live nextLive
  have sp := entry_site_stack_10 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (11 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 23#64 + BitVec.ofInt 64 (3) = base + 26#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_11 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (11 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (11 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (11 : EntrySite)))
    (nextPC : (step (entryInstruction (11 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (11 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_11 s live nextLive
  have sp := entry_site_stack_11 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (12 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 26#64 + BitVec.ofInt 64 (3) = base + 29#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_12 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (12 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (12 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (12 : EntrySite)))
    (nextPC : (step (entryInstruction (12 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (12 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_12 s live nextLive
  have sp := entry_site_stack_12 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (13 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 29#64 + BitVec.ofInt 64 (7) = base + 36#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_13 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (13 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (13 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (13 : EntrySite)))
    (nextPC : (step (entryInstruction (13 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (13 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_13 s live nextLive
  have sp := entry_site_stack_13 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (14 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 36#64 + BitVec.ofInt 64 (4) = base + 40#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_14 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (14 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (14 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (14 : EntrySite)))
    (nextPC : (step (entryInstruction (14 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (14 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_14 s live nextLive
  have sp := entry_site_stack_14 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (15 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 40#64 + BitVec.ofInt 64 (3) = base + 43#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_15 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (15 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (15 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (15 : EntrySite)))
    (nextPC : (step (entryInstruction (15 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (15 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_15 s live nextLive
  have sp := entry_site_stack_15 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (16 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 43#64 + BitVec.ofInt 64 (4) = base + 47#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_16 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (16 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (16 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (16 : EntrySite)))
    (nextPC : (step (entryInstruction (16 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (16 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_16 s live nextLive
  have sp := entry_site_stack_16 s live
  rcases pc with edge | edge
  · have dest : entrySitePC base j = entrySitePC base (17 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 47#64 + BitVec.ofInt 64 (2) = base + 49#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : entrySitePC base j = entrySitePC base (37 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 47#64 + BitVec.ofInt 64 (65) = base + 112#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem entry_transition_17 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (17 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (17 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (17 : EntrySite)))
    (nextPC : (step (entryInstruction (17 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (17 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_17 s live nextLive
  have sp := entry_site_stack_17 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (18 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 49#64 + BitVec.ofInt 64 (4) = base + 53#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_18 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (18 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (18 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (18 : EntrySite)))
    (nextPC : (step (entryInstruction (18 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (18 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_18 s live nextLive
  have sp := entry_site_stack_18 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (19 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 53#64 + BitVec.ofInt 64 (8) = base + 61#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_19 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (19 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (19 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (19 : EntrySite)))
    (nextPC : (step (entryInstruction (19 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (19 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_19 s live nextLive
  have sp := entry_site_stack_19 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (20 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 61#64 + BitVec.ofInt 64 (4) = base + 65#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_20 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (20 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (20 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (20 : EntrySite)))
    (nextPC : (step (entryInstruction (20 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (20 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_20 s live nextLive
  have sp := entry_site_stack_20 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (21 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 65#64 + BitVec.ofInt 64 (4) = base + 69#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_21 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (21 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (21 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (21 : EntrySite)))
    (nextPC : (step (entryInstruction (21 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (21 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_21 s live nextLive
  have sp := entry_site_stack_21 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (22 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 69#64 + BitVec.ofInt 64 (2) = base + 71#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_22 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (22 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (22 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (22 : EntrySite)))
    (nextPC : (step (entryInstruction (22 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (22 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_22 s live nextLive
  have sp := entry_site_stack_22 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (23 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 71#64 + BitVec.ofInt 64 (3) = base + 74#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_23 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (23 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (23 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (23 : EntrySite)))
    (nextPC : (step (entryInstruction (23 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (23 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_23 s live nextLive
  have sp := entry_site_stack_23 s live
  rcases pc with edge | edge
  · have dest : entrySitePC base j = entrySitePC base (24 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 74#64 + BitVec.ofInt 64 (2) = base + 76#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : entrySitePC base j = entrySitePC base (33 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 74#64 + BitVec.ofInt 64 (28) = base + 102#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem entry_transition_24 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (24 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (24 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (24 : EntrySite)))
    (nextPC : (step (entryInstruction (24 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (24 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_24 s live nextLive
  have sp := entry_site_stack_24 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (25 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 76#64 + BitVec.ofInt 64 (3) = base + 79#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_25 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (25 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (25 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (25 : EntrySite)))
    (nextPC : (step (entryInstruction (25 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (25 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_25 s live nextLive
  have sp := entry_site_stack_25 s live
  rcases pc with edge | edge
  · have dest : entrySitePC base j = entrySitePC base (26 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 79#64 + BitVec.ofInt 64 (2) = base + 81#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : entrySitePC base j = entrySitePC base (40 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 79#64 + BitVec.ofInt 64 (46) = base + 125#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem entry_transition_26 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (26 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (26 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (26 : EntrySite)))
    (nextPC : (step (entryInstruction (26 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (26 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_26 s live nextLive
  have sp := entry_site_stack_26 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (27 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 81#64 + BitVec.ofInt 64 (5) = base + 86#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_27 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (27 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (27 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (27 : EntrySite)))
    (nextPC : (step (entryInstruction (27 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (27 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_27 s live nextLive
  have sp := entry_site_stack_27 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (28 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 86#64 + BitVec.ofInt 64 (5) = base + 91#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_28 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (28 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (28 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (28 : EntrySite)))
    (nextPC : (step (entryInstruction (28 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (28 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_28 s live nextLive
  have sp := entry_site_stack_28 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (29 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 91#64 + BitVec.ofInt 64 (2) = base + 93#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_29 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (29 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (29 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (29 : EntrySite)))
    (nextPC : (step (entryInstruction (29 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (29 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_29 s live nextLive
  have sp := entry_site_stack_29 s live
  rcases pc with edge | edge
  · have dest : entrySitePC base j = entrySitePC base (30 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 93#64 + BitVec.ofInt 64 (2) = base + 95#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : entrySitePC base j = entrySitePC base (35 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 93#64 + BitVec.ofInt 64 (14) = base + 107#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem entry_transition_30 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (30 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (30 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (30 : EntrySite)))
    (nextPC : (step (entryInstruction (30 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (30 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_30 s live nextLive
  have sp := entry_site_stack_30 s live
  rcases pc with edge | edge
  · have dest : entrySitePC base j = entrySitePC base (31 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 95#64 + BitVec.ofInt 64 (2) = base + 97#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : entrySitePC base j = entrySitePC base (40 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 95#64 + BitVec.ofInt 64 (30) = base + 125#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem entry_transition_31 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (31 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (31 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (31 : EntrySite)))
    (nextPC : (step (entryInstruction (31 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (31 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_31 s live nextLive
  have sp := entry_site_stack_31 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (32 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 97#64 + BitVec.ofInt 64 (3) = base + 100#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_32 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (32 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (32 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (32 : EntrySite)))
    (nextPC : (step (entryInstruction (32 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (32 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_32 s live nextLive
  have sp := entry_site_stack_32 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (22 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 100#64 + BitVec.ofInt 64 (-29) = base + 71#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_33 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (33 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (33 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (33 : EntrySite)))
    (nextPC : (step (entryInstruction (33 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (33 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_33 s live nextLive
  have sp := entry_site_stack_33 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (34 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 102#64 + BitVec.ofInt 64 (3) = base + 105#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_34 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (34 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (34 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (34 : EntrySite)))
    (nextPC : (step (entryInstruction (34 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (34 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_34 s live nextLive
  have sp := entry_site_stack_34 s live
  rcases pc with edge | edge
  · have dest : entrySitePC base j = entrySitePC base (35 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 105#64 + BitVec.ofInt 64 (2) = base + 107#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : entrySitePC base j = entrySitePC base (56 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 105#64 + BitVec.ofInt 64 (97) = base + 202#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem entry_transition_35 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (35 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (35 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (35 : EntrySite)))
    (nextPC : (step (entryInstruction (35 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (35 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_35 s live nextLive
  have sp := entry_site_stack_35 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (36 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 107#64 + BitVec.ofInt 64 (3) = base + 110#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_36 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (36 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (36 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (36 : EntrySite)))
    (nextPC : (step (entryInstruction (36 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (36 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_36 s live nextLive
  have sp := entry_site_stack_36 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (15 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 110#64 + BitVec.ofInt 64 (-67) = base + 43#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_37 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (37 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (37 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (37 : EntrySite)))
    (nextPC : (step (entryInstruction (37 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (37 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_37 s live nextLive
  have sp := entry_site_stack_37 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (38 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 112#64 + BitVec.ofInt 64 (5) = base + 117#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_38 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (38 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (38 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (38 : EntrySite)))
    (nextPC : (step (entryInstruction (38 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (38 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_38 s live nextLive
  have sp := entry_site_stack_38 s live
  rcases pc with edge | edge
  · have dest : entrySitePC base j = entrySitePC base (39 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 117#64 + BitVec.ofInt 64 (6) = base + 123#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : entrySitePC base j = entrySitePC base (72 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 117#64 + BitVec.ofInt 64 (148) = base + 265#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem entry_transition_39 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (39 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (39 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (39 : EntrySite)))
    (nextPC : (step (entryInstruction (39 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (39 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_39 s live nextLive
  have sp := entry_site_stack_39 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (53 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 123#64 + BitVec.ofInt 64 (64) = base + 187#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_40 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (40 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (40 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (40 : EntrySite)))
    (nextPC : (step (entryInstruction (40 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (40 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_40 s live nextLive
  have sp := entry_site_stack_40 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (41 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 125#64 + BitVec.ofInt 64 (5) = base + 130#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_41 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (41 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (41 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (41 : EntrySite)))
    (nextPC : (step (entryInstruction (41 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (41 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_41 s live nextLive
  have sp := entry_site_stack_41 s live
  rcases pc with edge | edge
  · have dest : entrySitePC base j = entrySitePC base (42 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 130#64 + BitVec.ofInt 64 (6) = base + 136#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : entrySitePC base j = entrySitePC base (72 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 130#64 + BitVec.ofInt 64 (135) = base + 265#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem entry_transition_42 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (42 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (42 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (42 : EntrySite)))
    (nextPC : (step (entryInstruction (42 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (42 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_42 s live nextLive
  have sp := entry_site_stack_42 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (43 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 136#64 + BitVec.ofInt 64 (4) = base + 140#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_43 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (43 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (43 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (43 : EntrySite)))
    (nextPC : (step (entryInstruction (43 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (43 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_43 s live nextLive
  have sp := entry_site_stack_43 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (44 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 140#64 + BitVec.ofInt 64 (5) = base + 145#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_44 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (44 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (44 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (44 : EntrySite)))
    (nextPC : (step (entryInstruction (44 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (44 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_44 s live nextLive
  have sp := entry_site_stack_44 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (45 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 145#64 + BitVec.ofInt 64 (5) = base + 150#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_45 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (45 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (45 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (45 : EntrySite)))
    (nextPC : (step (entryInstruction (45 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (45 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_45 s live nextLive
  have sp := entry_site_stack_45 s live
  rcases pc with edge | edge
  · have dest : entrySitePC base j = entrySitePC base (46 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 150#64 + BitVec.ofInt 64 (2) = base + 152#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide
  · have dest : entrySitePC base j = entrySitePC base (53 : EntrySite) := by
      rw [← nextPC,edge,atPC]
      change base + 150#64 + BitVec.ofInt 64 (37) = base + 187#64
      bv_decide
    have same := entry_site_injective dest
    subst j
    rw [sp,atSP]
    change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
    bv_decide

private theorem entry_transition_46 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (46 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (46 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (46 : EntrySite)))
    (nextPC : (step (entryInstruction (46 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (46 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_46 s live nextLive
  have sp := entry_site_stack_46 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (47 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 152#64 + BitVec.ofInt 64 (6) = base + 158#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_47 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (47 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (47 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (47 : EntrySite)))
    (nextPC : (step (entryInstruction (47 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (47 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_47 s live nextLive
  have sp := entry_site_stack_47 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (48 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 158#64 + BitVec.ofInt 64 (8) = base + 166#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_48 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (48 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (48 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (48 : EntrySite)))
    (nextPC : (step (entryInstruction (48 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (48 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_48 s live nextLive
  have sp := entry_site_stack_48 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (49 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 166#64 + BitVec.ofInt 64 (4) = base + 170#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_49 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (49 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (49 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (49 : EntrySite)))
    (nextPC : (step (entryInstruction (49 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (49 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_49 s live nextLive
  have sp := entry_site_stack_49 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (50 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 170#64 + BitVec.ofInt 64 (5) = base + 175#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_51 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (51 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (51 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (51 : EntrySite)))
    (nextPC : (step (entryInstruction (51 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (51 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_51 s live nextLive
  have sp := entry_site_stack_51 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (52 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 180#64 + BitVec.ofInt 64 (5) = base + 185#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_52 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (52 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (52 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (52 : EntrySite)))
    (nextPC : (step (entryInstruction (52 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (52 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_52 s live nextLive
  have sp := entry_site_stack_52 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (44 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 185#64 + BitVec.ofInt 64 (-40) = base + 145#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_53 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (53 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (53 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (53 : EntrySite)))
    (nextPC : (step (entryInstruction (53 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (53 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_53 s live nextLive
  have sp := entry_site_stack_53 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (54 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 187#64 + BitVec.ofInt 64 (4) = base + 191#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_54 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (54 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (54 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (54 : EntrySite)))
    (nextPC : (step (entryInstruction (54 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (54 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_54 s live nextLive
  have sp := entry_site_stack_54 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (55 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 191#64 + BitVec.ofInt 64 (4) = base + 195#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_55 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (55 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (55 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (55 : EntrySite)))
    (nextPC : (step (entryInstruction (55 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (55 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_55 s live nextLive
  have sp := entry_site_stack_55 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (56 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 195#64 + BitVec.ofInt 64 (7) = base + 202#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_56 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (56 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (56 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (56 : EntrySite)))
    (nextPC : (step (entryInstruction (56 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (56 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_56 s live nextLive
  have sp := entry_site_stack_56 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (57 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 202#64 + BitVec.ofInt 64 (4) = base + 206#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_57 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (57 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (57 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (57 : EntrySite)))
    (nextPC : (step (entryInstruction (57 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (57 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_57 s live nextLive
  have sp := entry_site_stack_57 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (58 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 206#64 + BitVec.ofInt 64 (8) = base + 214#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_58 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (58 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (58 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (58 : EntrySite)))
    (nextPC : (step (entryInstruction (58 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (58 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_58 s live nextLive
  have sp := entry_site_stack_58 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (59 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 214#64 + BitVec.ofInt 64 (5) = base + 219#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_59 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (59 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (59 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (59 : EntrySite)))
    (nextPC : (step (entryInstruction (59 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (59 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_59 s live nextLive
  have sp := entry_site_stack_59 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (60 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 219#64 + BitVec.ofInt 64 (3) = base + 222#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_60 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (60 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (60 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (60 : EntrySite)))
    (nextPC : (step (entryInstruction (60 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (60 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_60 s live nextLive
  have sp := entry_site_stack_60 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (61 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 222#64 + BitVec.ofInt 64 (4) = base + 226#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_61 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (61 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (61 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (61 : EntrySite)))
    (nextPC : (step (entryInstruction (61 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (61 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_61 s live nextLive
  have sp := entry_site_stack_61 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (62 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 226#64 + BitVec.ofInt 64 (4) = base + 230#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_62 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (62 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (62 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (62 : EntrySite)))
    (nextPC : (step (entryInstruction (62 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (62 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_62 s live nextLive
  have sp := entry_site_stack_62 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (63 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 230#64 + BitVec.ofInt 64 (3) = base + 233#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_63 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (63 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (63 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (63 : EntrySite)))
    (nextPC : (step (entryInstruction (63 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (63 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_63 s live nextLive
  have sp := entry_site_stack_63 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (64 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 233#64 + BitVec.ofInt 64 (3) = base + 236#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_65 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (65 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (65 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (65 : EntrySite)))
    (nextPC : (step (entryInstruction (65 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (65 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_65 s live nextLive
  have sp := entry_site_stack_65 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (66 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 241#64 + BitVec.ofInt 64 (5) = base + 246#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_66 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (66 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (66 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (66 : EntrySite)))
    (nextPC : (step (entryInstruction (66 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (66 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_66 s live nextLive
  have sp := entry_site_stack_66 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (67 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 246#64 + BitVec.ofInt 64 (4) = base + 250#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_67 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (67 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (67 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (67 : EntrySite)))
    (nextPC : (step (entryInstruction (67 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (67 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_67 s live nextLive
  have sp := entry_site_stack_67 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (68 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 250#64 + BitVec.ofInt 64 (3) = base + 253#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_68 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (68 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (68 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (68 : EntrySite)))
    (nextPC : (step (entryInstruction (68 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (68 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_68 s live nextLive
  have sp := entry_site_stack_68 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (69 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 253#64 + BitVec.ofInt 64 (3) = base + 256#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_70 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (70 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (70 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (70 : EntrySite)))
    (nextPC : (step (entryInstruction (70 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (70 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_70 s live nextLive
  have sp := entry_site_stack_70 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (71 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 261#64 + BitVec.ofInt 64 (2) = base + 263#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_71 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (71 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (71 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (71 : EntrySite)))
    (nextPC : (step (entryInstruction (71 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (71 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_71 s live nextLive
  have sp := entry_site_stack_71 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (73 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 263#64 + BitVec.ofInt 64 (7) = base + 270#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_72 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (72 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (72 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (72 : EntrySite)))
    (nextPC : (step (entryInstruction (72 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (72 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_72 s live nextLive
  have sp := entry_site_stack_72 s live
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (73 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 265#64 + BitVec.ofInt 64 (5) = base + 270#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 = initial.regs.rsp - 72#64
  bv_decide

private theorem entry_transition_73 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (73 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (73 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (73 : EntrySite)))
    (nextPC : (step (entryInstruction (73 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (73 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_73 s live nextLive
  have sp := entry_site_stack_73 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (74 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 270#64 + BitVec.ofInt 64 (4) = base + 274#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 72#64 + 24#64 = initial.regs.rsp - 48#64
  bv_decide

private theorem entry_transition_74 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (74 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (74 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (74 : EntrySite)))
    (nextPC : (step (entryInstruction (74 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (74 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_74 s live nextLive
  have sp := entry_site_stack_74 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (75 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 274#64 + BitVec.ofInt 64 (2) = base + 276#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 48#64 + 8#64 = initial.regs.rsp - 40#64
  bv_decide

private theorem entry_transition_75 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (75 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (75 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (75 : EntrySite)))
    (nextPC : (step (entryInstruction (75 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (75 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_75 s live nextLive
  have sp := entry_site_stack_75 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (76 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 276#64 + BitVec.ofInt 64 (2) = base + 278#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 40#64 + 8#64 = initial.regs.rsp - 32#64
  bv_decide

private theorem entry_transition_76 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (76 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (76 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (76 : EntrySite)))
    (nextPC : (step (entryInstruction (76 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (76 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_76 s live nextLive
  have sp := entry_site_stack_76 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (77 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 278#64 + BitVec.ofInt 64 (2) = base + 280#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 32#64 + 8#64 = initial.regs.rsp - 24#64
  bv_decide

private theorem entry_transition_77 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (77 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (77 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (77 : EntrySite)))
    (nextPC : (step (entryInstruction (77 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (77 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_77 s live nextLive
  have sp := entry_site_stack_77 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (78 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 280#64 + BitVec.ofInt 64 (2) = base + 282#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 24#64 + 8#64 = initial.regs.rsp - 16#64
  bv_decide

private theorem entry_transition_78 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (78 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (78 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (78 : EntrySite)))
    (nextPC : (step (entryInstruction (78 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (78 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_78 s live nextLive
  have sp := entry_site_stack_78 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (79 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 282#64 + BitVec.ofInt 64 (1) = base + 283#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 16#64 + 8#64 = initial.regs.rsp - 8#64
  bv_decide

private theorem entry_transition_79 {base : Address} {initial s : Cpu} {j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction (79 : EntrySite)) s).ms = none)
    (atPC : s.rip = entrySitePC base (79 : EntrySite))
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth (79 : EntrySite)))
    (nextPC : (step (entryInstruction (79 : EntrySite)) s).rip = entrySitePC base j) :
    (step (entryInstruction (79 : EntrySite)) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have pc := entry_site_pc_79 s live nextLive
  have sp := entry_site_stack_79 s live nextLive
  have edge := pc
  have dest : entrySitePC base j = entrySitePC base (80 : EntrySite) := by
    rw [← nextPC,edge,atPC]
    change base + 283#64 + BitVec.ofInt 64 (1) = base + 284#64
    bv_decide
  have same := entry_site_injective dest
  subst j
  rw [sp,atSP]
  change initial.regs.rsp - 8#64 + 8#64 = initial.regs.rsp - 0#64
  bv_decide

def entryOrdinarySites : List EntrySite := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,51,52,53,54,55,56,57,58,59,60,61,62,63,65,66,67,68,70,71,72,73,74,75,76,77,78,79]
theorem entry_ordinary_member : ∀ i : EntrySite, i.val ≠ 50 → i.val ≠ 64 → i.val ≠ 69 → i.val ≠ 80 → i ∈ entryOrdinarySites := by decide +kernel

theorem entry_transition {base : Address} {initial s : Cpu} {i j : EntrySite}
    (live : s.ms = none) (nextLive : (step (entryInstruction i) s).ms = none)
    (atPC : s.rip = entrySitePC base i)
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth i))
    (nextPC : (step (entryInstruction i) s).rip = entrySitePC base j)
    (a : i.val ≠ 50) (b : i.val ≠ 64) (c : i.val ≠ 69) (d : i.val ≠ 80) :
    (step (entryInstruction i) s).regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (entryDepth j) := by
  have member := entry_ordinary_member i a b c d
  simp only [entryOrdinarySites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact entry_transition_0 live nextLive atPC atSP nextPC
  · exact entry_transition_1 live nextLive atPC atSP nextPC
  · exact entry_transition_2 live nextLive atPC atSP nextPC
  · exact entry_transition_3 live nextLive atPC atSP nextPC
  · exact entry_transition_4 live nextLive atPC atSP nextPC
  · exact entry_transition_5 live nextLive atPC atSP nextPC
  · exact entry_transition_6 live nextLive atPC atSP nextPC
  · exact entry_transition_7 live nextLive atPC atSP nextPC
  · exact entry_transition_8 live nextLive atPC atSP nextPC
  · exact entry_transition_9 live nextLive atPC atSP nextPC
  · exact entry_transition_10 live nextLive atPC atSP nextPC
  · exact entry_transition_11 live nextLive atPC atSP nextPC
  · exact entry_transition_12 live nextLive atPC atSP nextPC
  · exact entry_transition_13 live nextLive atPC atSP nextPC
  · exact entry_transition_14 live nextLive atPC atSP nextPC
  · exact entry_transition_15 live nextLive atPC atSP nextPC
  · exact entry_transition_16 live nextLive atPC atSP nextPC
  · exact entry_transition_17 live nextLive atPC atSP nextPC
  · exact entry_transition_18 live nextLive atPC atSP nextPC
  · exact entry_transition_19 live nextLive atPC atSP nextPC
  · exact entry_transition_20 live nextLive atPC atSP nextPC
  · exact entry_transition_21 live nextLive atPC atSP nextPC
  · exact entry_transition_22 live nextLive atPC atSP nextPC
  · exact entry_transition_23 live nextLive atPC atSP nextPC
  · exact entry_transition_24 live nextLive atPC atSP nextPC
  · exact entry_transition_25 live nextLive atPC atSP nextPC
  · exact entry_transition_26 live nextLive atPC atSP nextPC
  · exact entry_transition_27 live nextLive atPC atSP nextPC
  · exact entry_transition_28 live nextLive atPC atSP nextPC
  · exact entry_transition_29 live nextLive atPC atSP nextPC
  · exact entry_transition_30 live nextLive atPC atSP nextPC
  · exact entry_transition_31 live nextLive atPC atSP nextPC
  · exact entry_transition_32 live nextLive atPC atSP nextPC
  · exact entry_transition_33 live nextLive atPC atSP nextPC
  · exact entry_transition_34 live nextLive atPC atSP nextPC
  · exact entry_transition_35 live nextLive atPC atSP nextPC
  · exact entry_transition_36 live nextLive atPC atSP nextPC
  · exact entry_transition_37 live nextLive atPC atSP nextPC
  · exact entry_transition_38 live nextLive atPC atSP nextPC
  · exact entry_transition_39 live nextLive atPC atSP nextPC
  · exact entry_transition_40 live nextLive atPC atSP nextPC
  · exact entry_transition_41 live nextLive atPC atSP nextPC
  · exact entry_transition_42 live nextLive atPC atSP nextPC
  · exact entry_transition_43 live nextLive atPC atSP nextPC
  · exact entry_transition_44 live nextLive atPC atSP nextPC
  · exact entry_transition_45 live nextLive atPC atSP nextPC
  · exact entry_transition_46 live nextLive atPC atSP nextPC
  · exact entry_transition_47 live nextLive atPC atSP nextPC
  · exact entry_transition_48 live nextLive atPC atSP nextPC
  · exact entry_transition_49 live nextLive atPC atSP nextPC
  · exact entry_transition_51 live nextLive atPC atSP nextPC
  · exact entry_transition_52 live nextLive atPC atSP nextPC
  · exact entry_transition_53 live nextLive atPC atSP nextPC
  · exact entry_transition_54 live nextLive atPC atSP nextPC
  · exact entry_transition_55 live nextLive atPC atSP nextPC
  · exact entry_transition_56 live nextLive atPC atSP nextPC
  · exact entry_transition_57 live nextLive atPC atSP nextPC
  · exact entry_transition_58 live nextLive atPC atSP nextPC
  · exact entry_transition_59 live nextLive atPC atSP nextPC
  · exact entry_transition_60 live nextLive atPC atSP nextPC
  · exact entry_transition_61 live nextLive atPC atSP nextPC
  · exact entry_transition_62 live nextLive atPC atSP nextPC
  · exact entry_transition_63 live nextLive atPC atSP nextPC
  · exact entry_transition_65 live nextLive atPC atSP nextPC
  · exact entry_transition_66 live nextLive atPC atSP nextPC
  · exact entry_transition_67 live nextLive atPC atSP nextPC
  · exact entry_transition_68 live nextLive atPC atSP nextPC
  · exact entry_transition_70 live nextLive atPC atSP nextPC
  · exact entry_transition_71 live nextLive atPC atSP nextPC
  · exact entry_transition_72 live nextLive atPC atSP nextPC
  · exact entry_transition_73 live nextLive atPC atSP nextPC
  · exact entry_transition_74 live nextLive atPC atSP nextPC
  · exact entry_transition_75 live nextLive atPC atSP nextPC
  · exact entry_transition_76 live nextLive atPC atSP nextPC
  · exact entry_transition_77 live nextLive atPC atSP nextPC
  · exact entry_transition_78 live nextLive atPC atSP nextPC
  · exact entry_transition_79 live nextLive atPC atSP nextPC


theorem wrapper_depth_le : ∀ i : Site, wrapperDepth i ≤ 72 := by decide +kernel

theorem entry_depth_le : ∀ i : EntrySite, entryDepth i ≤ 72 := by decide +kernel

theorem wrapper_depth_nat {s initial : Cpu} {i : Site}
    (lower : 160 ≤ initial.regs.rsp.toNat)
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth i)) :
    initial.regs.rsp.toNat - 160 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat ≤ initial.regs.rsp.toNat + 8 := by
  have depth := wrapper_depth_le i
  have modDepth : wrapperDepth i % 2^64 = wrapperDepth i := Nat.mod_eq_of_lt (by omega)
  have fit : (BitVec.ofNat 64 (wrapperDepth i)).toNat ≤ initial.regs.rsp.toNat := by
    rw [BitVec.toNat_ofNat, modDepth]
    omega
  rw [atSP, BitVec.toNat_sub_of_le fit, BitVec.toNat_ofNat, modDepth]
  omega

theorem entry_depth_nat {s child initial : Cpu} {i : EntrySite}
    (lower : 160 ≤ initial.regs.rsp.toNat)
    (childSP : child.regs.rsp = initial.regs.rsp - 80#64)
    (atSP : s.regs.rsp = child.regs.rsp - BitVec.ofNat 64 (entryDepth i)) :
    initial.regs.rsp.toNat - 160 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat ≤ initial.regs.rsp.toNat + 8 := by
  have depth := entry_depth_le i
  have childNat : child.regs.rsp.toNat = initial.regs.rsp.toNat - 80 := by
    rw [childSP, BitVec.toNat_sub_of_le (by change 80 ≤ initial.regs.rsp.toNat; omega)]
    rfl
  have modDepth : entryDepth i % 2^64 = entryDepth i := Nat.mod_eq_of_lt (by omega)
  have fit : (BitVec.ofNat 64 (entryDepth i)).toNat ≤ child.regs.rsp.toNat := by
    rw [BitVec.toNat_ofNat, modDepth, childNat]
    omega
  rw [atSP, BitVec.toNat_sub_of_le fit, BitVec.toNat_ofNat, modDepth, childNat]
  omega

theorem deepest_child_nat {s initial : Cpu}
    (lower : 160 ≤ initial.regs.rsp.toNat)
    (child : s.regs.rsp = initial.regs.rsp - 160#64 ∨
      s.regs.rsp = (initial.regs.rsp - 160#64) + 8#64) :
    initial.regs.rsp.toNat - 160 ≤ s.regs.rsp.toNat ∧ s.regs.rsp.toNat ≤ initial.regs.rsp.toNat + 8 := by
  have max := initial.regs.rsp.isLt
  have subtract : (initial.regs.rsp - 160#64).toNat = initial.regs.rsp.toNat - 160 := by
    rw [BitVec.toNat_sub_of_le (by change 160 ≤ initial.regs.rsp.toNat; omega)]
    rfl
  rcases child with child | child
  · rw [child, subtract]
    omega
  · rw [child, BitVec.toNat_add, subtract]
    have fit : initial.regs.rsp.toNat - 160 + (8#64).toNat < 2^64 := by
      change initial.regs.rsp.toNat - 160 + 8 < 2^64
      omega
    rw [Nat.mod_eq_of_lt fit]
    change initial.regs.rsp.toNat - 160 ≤ initial.regs.rsp.toNat - 160 + 8 ∧
      initial.regs.rsp.toNat - 160 + 8 ≤ initial.regs.rsp.toNat + 8
    omega

theorem wrapper_call_depth {s initial : Cpu} {i : Site}
    (live : s.ms = none) (nextLive : (step (instructionAt i) s).ms = none)
    (site : i = 18 ∨ i = 30 ∨ i = 43 ∨ i = 49)
    (atSP : s.regs.rsp = initial.regs.rsp - BitVec.ofNat 64 (wrapperDepth i)) :
    (step (instructionAt i) s).regs.rsp = initial.regs.rsp - 80#64 := by
  rcases site with rfl | rfl | rfl | rfl
  all_goals change s.regs.rsp = initial.regs.rsp - 72#64 at atSP
  · rw [wrapper_site_stack_18 s live nextLive, atSP]; bv_decide
  · rw [wrapper_site_stack_30 s live nextLive, atSP]; bv_decide
  · rw [wrapper_site_stack_43 s live nextLive, atSP]; bv_decide
  · rw [wrapper_site_stack_49 s live nextLive, atSP]; bv_decide

theorem entry_call_depth {s child : Cpu} {i : EntrySite}
    (live : s.ms = none)
    (nextLive : (step (Discv5.EntrySet.X86_64.instructionAt i) s).ms = none)
    (site : i = 50 ∨ i = 64 ∨ i = 69)
    (atSP : s.regs.rsp = child.regs.rsp - BitVec.ofNat 64 (entryDepth i)) :
    (step (Discv5.EntrySet.X86_64.instructionAt i) s).regs.rsp = child.regs.rsp - 80#64 := by
  rcases site with rfl | rfl | rfl
  all_goals change s.regs.rsp = child.regs.rsp - 72#64 at atSP
  · rw [entry_site_stack_50 s live nextLive, atSP]; bv_decide
  · rw [entry_site_stack_64 s live nextLive, atSP]; bv_decide
  · rw [entry_site_stack_69 s live nextLive, atSP]; bv_decide

end Discv5.SetEndpoint.X86_64
