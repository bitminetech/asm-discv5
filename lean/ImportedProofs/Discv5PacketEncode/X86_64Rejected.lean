import ImportedProofs.Discv5PacketEncode.X86_64Checked

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile platformState)

set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable {l : Layout} {i : Input} {s : Cpu} {targets : Children} {calls : CallWords}

theorem outside_sizes (entry : SaveEntry targets calls s) {addr : Val}
    (out : ¬(stack s).Contains addr) : OffSizes (stack s).base addr := by
  intro off choices j hj eq
  apply out
  rw [eq]
  have frame : (stack s).base.toNat = s.regs.rsp.toNat - 2424 :=
    BitVec.toNat_sub_of_le entry.stackLower
  have size : (stack s).size = 2424 := rfl
  have endBound := s.regs.rsp.isLt
  have lower := entry.stackLower
  have offsets : off.toNat = 2344 ∨ off.toNat = 2352 := by
    rcases choices with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  unfold Discv5.Baseline.Region.Contains
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem checked_frame (s : Cpu) (l : Layout) (i : Input) : Kept (frameState s) (checkedState l s i) := by
  obtain ⟨_,_,_,_,_,_,_,sp,mem⟩ := input_abi (frameState s) i.flag.toBitVec
  exact (Kept.of_mem sp mem).trans (preflight_frame s.rip _ l.recordCount
    (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))

def rejectionOps (s u : Cpu) (choice : Choice) : List (Cpu × Instr) :=
  if choice = .invalid then
    (u,⟨.mov .d (.reg .rax) (.imm 6),5⟩) :: finishTrace s (invalidStatus u)
  else finishTrace s u

theorem rejected_run (valid : l.Valid i) (entry : SaveEntry targets calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    (fits : s.regs.rsp.toNat + 8 ≤ 2^64)
    (canon : canonical (continuation s) = true)
    (failed : (l.statusChoice i).status ≠ 0#64) :
    let u := checkedState l s i
    let result := l.statusChoice i
    l.Correct i result ∧
    ∃ tr t, tr = rejectionOps s (checkedState l s i) (l.statusChoice i) ∧
      Path s.rip s (checkTrace l s i ++ tr) t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
      (∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a) ∧
      t.regs.rax = result.status ∧ Nonvolatile s t ∧ platformState t = platformState u := by
  obtain ⟨path,next,verdict,correct⟩ := entry_contract valid entry data
  refine ⟨correct,?_⟩
  have keep := checked_frame s l i
  obtain ⟨sp,saved,link⟩ := saved_at_exit entry fits keep
  have outside : ∀ a, ¬(stack s).Contains a → (checkedState l s i).mem.read a = s.mem.read a := by
    intro a out
    rw [keep.same a (by rw [(setup_cursor s).2.1]; exact outside_sizes entry out),
      (setup_cursor s).2.2.1]
    exact spills_outside entry 6 (by decide) out
  cases h : l.statusChoice i <;> rw [h] at failed next verdict
  · obtain ⟨run,pc,rsp,live,mem,code,rest⟩ := invalid_return entry next sp saved canon link
    exact ⟨_,_,rfl,path.append run,pc,rsp,live,fun a ha => by rw [mem]; exact outside a ha,code,rest⟩
  · obtain ⟨run,pc,rsp,live,mem,code,rest⟩ := finish entry next sp saved canon link
    exact ⟨_,_,rfl,path.append run,pc,rsp,live,fun a ha => by rw [mem]; exact outside a ha,
      code.trans verdict,rest⟩
  · exact False.elim (failed rfl)

end Discv5.PacketEncode.X86_64
