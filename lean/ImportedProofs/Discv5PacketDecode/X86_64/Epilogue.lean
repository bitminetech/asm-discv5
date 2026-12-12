import ImportedProofs.Discv5PacketDecode.X86_64.AuthCopy

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open EthLibPacket.Networking.Discv5 (NodeId)

private theorem pop_read (s : Cpu) (reg : GPR) (width : Nat) :
    localAccesses s (restoreReg reg width) = some [⟨false, s.regs.get .rsp, 8⟩] := rfl

private theorem return_read (s : Cpu) :
    localAccesses s returnInst = some [⟨false, s.regs.get .rsp, 8⟩] := rfl

private def epiloguePath : List (Nat × Instr) :=
  [741, 748, 750, 752, 754, 756, 757, 758].zip (restore ++ [returnInst])

set_option maxRecDepth 16000 in
theorem Entry.epilogue_replay {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (pc : s.rip = p.wrapper + 741#64)
    (live : s.ms = none) (stack : s.regs.get .rsp = privateStack initial) (images : Images p s) :
    ∃ trace, Replay p.wrapper p.calls a s trace (step returnInst (runLinear restore s)) ∧
      trace = linearEvents (restore ++ [returnInst]) s := by
  let s0 := step release s
  have s0Step := step_release s live
  have s0PC : s0.rip = p.wrapper + 748#64 := by simp [s0, s0Step, pc, BitVec.add_assoc]
  have s0Live : s0.ms = none := by simp [s0, s0Step, live]
  have s0SP : s0.regs.get .rsp = privateStack initial + 1064#64 := by simp [s0, s0Step, stack]
  let s1 := step (restoreReg .r15 2) s0
  have s1Step := step_restore s0 s0Live .r15 2 (by decide)
  have s1PC : s1.rip = p.wrapper + 750#64 := by
    change (step (restoreReg .r15 2) s0).rip = _
    rw [s1Step, s0PC, BitVec.add_assoc]
    rfl
  have s1Live : s1.ms = none := by
    change (step (restoreReg .r15 2) s0).ms = _
    rw [s1Step]
    exact s0Live
  have s1SP : s1.regs.get .rsp = privateStack initial + 1072#64 := by
    change (step (restoreReg .r15 2) s0).regs.get .rsp = _
    simp [s1Step, Regs.get_set_ne, s0SP, BitVec.add_assoc]
  let s2 := step (restoreReg .r14 2) s1
  have s2Step := step_restore s1 s1Live .r14 2 (by decide)
  have s2PC : s2.rip = p.wrapper + 752#64 := by
    change (step (restoreReg .r14 2) s1).rip = _
    rw [s2Step, s1PC, BitVec.add_assoc]
    rfl
  have s2Live : s2.ms = none := by
    change (step (restoreReg .r14 2) s1).ms = _
    rw [s2Step]
    exact s1Live
  have s2SP : s2.regs.get .rsp = privateStack initial + 1080#64 := by
    change (step (restoreReg .r14 2) s1).regs.get .rsp = _
    simp [s2Step, Regs.get_set_ne, s1SP, BitVec.add_assoc]
  let s3 := step (restoreReg .r13 2) s2
  have s3Step := step_restore s2 s2Live .r13 2 (by decide)
  have s3PC : s3.rip = p.wrapper + 754#64 := by
    change (step (restoreReg .r13 2) s2).rip = _
    rw [s3Step, s2PC, BitVec.add_assoc]
    rfl
  have s3Live : s3.ms = none := by
    change (step (restoreReg .r13 2) s2).ms = _
    rw [s3Step]
    exact s2Live
  have s3SP : s3.regs.get .rsp = privateStack initial + 1088#64 := by
    change (step (restoreReg .r13 2) s2).regs.get .rsp = _
    simp [s3Step, Regs.get_set_ne, s2SP, BitVec.add_assoc]
  let s4 := step (restoreReg .r12 2) s3
  have s4Step := step_restore s3 s3Live .r12 2 (by decide)
  have s4PC : s4.rip = p.wrapper + 756#64 := by
    change (step (restoreReg .r12 2) s3).rip = _
    rw [s4Step, s3PC, BitVec.add_assoc]
    rfl
  have s4Live : s4.ms = none := by
    change (step (restoreReg .r12 2) s3).ms = _
    rw [s4Step]
    exact s3Live
  have s4SP : s4.regs.get .rsp = privateStack initial + 1096#64 := by
    change (step (restoreReg .r12 2) s3).regs.get .rsp = _
    simp [s4Step, Regs.get_set_ne, s3SP, BitVec.add_assoc]
  let s5 := step (restoreReg .rbp 1) s4
  have s5Step := step_restore s4 s4Live .rbp 1 (by decide)
  have s5PC : s5.rip = p.wrapper + 757#64 := by
    change (step (restoreReg .rbp 1) s4).rip = _
    rw [s5Step, s4PC, BitVec.add_assoc]
    rfl
  have s5Live : s5.ms = none := by
    change (step (restoreReg .rbp 1) s4).ms = _
    rw [s5Step]
    exact s4Live
  have s5SP : s5.regs.get .rsp = privateStack initial + 1104#64 := by
    change (step (restoreReg .rbp 1) s4).regs.get .rsp = _
    simp [s5Step, Regs.get_set_ne, s4SP, BitVec.add_assoc]
  let s6 := step (restoreReg .rbx 1) s5
  have s6Step := step_restore s5 s5Live .rbx 1 (by decide)
  have s6PC : s6.rip = p.wrapper + 758#64 := by
    change (step (restoreReg .rbx 1) s5).rip = _
    rw [s6Step, s5PC, BitVec.add_assoc]
    rfl
  have s6Live : s6.ms = none := by
    change (step (restoreReg .rbx 1) s5).ms = _
    rw [s6Step]
    exact s5Live
  have s6SP : s6.regs.get .rsp = privateStack initial + 1112#64 := by
    change (step (restoreReg .rbx 1) s5).regs.get .rsp = _
    simp [s6Step, Regs.get_set_ne, s5SP, BitVec.add_assoc]

  have stack_read {state : Cpu} {off : Nat}
      (slot : state.regs.get .rsp = privateStack initial + BitVec.ofNat 64 off)
      (fit : 1432 + off + 8 ≤ 2544) (x : Val) (hit : DataByte ⟨false, state.regs.get .rsp, 8⟩ x) :
      (p.scope initial packet.size).protected x := by
    rw [slot, privateStack_base initial off] at hit
    exact .inr (entry.region_stack fit hit)
  have returnSlot : s6.regs.get .rsp = initial.regs.rsp := by
    rw [s6SP, privateStack, BitVec.sub_add_cancel]
    rfl
  have returnValid : (returnRegion initial).Valid := by
    exact entry.stackHigh
  have path : ReadyPath p initial packet.size epiloguePath s := by
    simp only [epiloguePath, restore, List.cons_append, List.nil_append, List.zip_cons_cons,
      List.zip_nil_left, ReadyPath]
    refine ⟨.empty pc (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) live rfl,
      ⟨s0PC, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        s0Live, one_read (pop_read s0 .r15 2) (stack_read s0SP (by decide))⟩,
      ⟨s1PC, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        s1Live, one_read (pop_read s1 .r14 2) (stack_read s1SP (by decide))⟩,
      ⟨s2PC, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        s2Live, one_read (pop_read s2 .r13 2) (stack_read s2SP (by decide))⟩,
      ⟨s3PC, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        s3Live, one_read (pop_read s3 .r12 2) (stack_read s3SP (by decide))⟩,
      ⟨s4PC, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        s4Live, one_read (pop_read s4 .rbp 1) (stack_read s4SP (by decide))⟩,
      ⟨s5PC, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        s5Live, one_read (pop_read s5 .rbx 1) (stack_read s5SP (by decide))⟩,
      ⟨s6PC, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
        s6Live, one_read (return_read s6) ?_⟩, trivial⟩
    intro x hit
    rw [returnSlot] at hit
    have held : (returnRegion initial).Contains x :=
      dataIn returnValid (offset := 0) (width := 8) (by change 8 ≤ 8; decide)
        (by simpa [returnRegion] using hit)
    exact .inl (.inr (.inr (.inl held)))
  obtain ⟨trace, ran⟩ := entry.execute_path images path
  exact ⟨trace, ran.replay, ran.events_eq⟩

private theorem pops_public (pops : List (GPR × Nat))
    (nonStack : ∀ q ∈ pops, GPR.rsp ≠ q.1)
    {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    linearEvents (pops.map (fun q => restoreReg q.1 q.2) ++ [returnInst]) s =
      linearEvents (pops.map (fun q => restoreReg q.1 q.2) ++ [returnInst]) t := by
  induction pops generalizing s t with
  | nil =>
    simp only [List.map_nil, List.nil_append, linearEvents, pc]
    have observe (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state returnInst =
        some [⟨false, state.regs.get .rsp, 8⟩] := rfl
    rw [observe, observe, sp]
  | cons head tail ih =>
    have nonStackHead := nonStack head (List.mem_cons_self ..)
    have observe (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state (restoreReg head.1 head.2) =
        some [⟨false, state.regs.get .rsp, 8⟩] := rfl
    simp only [List.map_cons, List.cons_append, linearEvents, observe, pc, sp, true_and, List.cons.injEq]
    apply ih (fun q h => nonStack q (.tail _ h))
    · rw [step_restore _ liveS _ _ nonStackHead, step_restore _ liveT _ _ nonStackHead, pc]
    · rw [step_restore _ liveS _ _ nonStackHead, step_restore _ liveT _ _ nonStackHead]
      simp [Regs.get_set_ne, Ne.symm nonStackHead, sp]
    · rw [step_restore _ liveS _ _ nonStackHead]; exact liveS
    · rw [step_restore _ liveT _ _ nonStackHead]; exact liveT

theorem restore_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    linearEvents (restore ++ [returnInst]) s = linearEvents (restore ++ [returnInst]) t := by
  let pops : List (GPR × Nat) := [(.r15, 2), (.r14, 2), (.r13, 2), (.r12, 2), (.rbp, 1), (.rbx, 1)]
  change linearEvents (release :: (pops.map (fun q => restoreReg q.1 q.2) ++ [returnInst])) s =
    linearEvents (release :: (pops.map (fun q => restoreReg q.1 q.2) ++ [returnInst])) t
  have noAccess (state : Cpu) : Crypto.HMACSHA256.X86_64.localAccesses state release = some [] := rfl
  simp only [linearEvents, pc, noAccess, List.cons.injEq, true_and]
  apply pops_public pops (by decide)
  · rw [step_release _ liveS, step_release _ liveT, pc]
  · rw [step_release _ liveS, step_release _ liveT]
    simp [sp]
  · rw [step_release _ liveS]; exact liveS
  · rw [step_release _ liveT]; exact liveT

end Discv5.PacketDecode.X86_64
