import Proofs.Discv5ShellReceiveARM64WindowsPacket
import Proofs.Discv5BucketARM64Execute

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.Bucket.ARM64 (loadPair load_offset)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

private abbrev r : BitVec 5 → Reg := .gpr

def savedBase (s : State) : Address := s.sp - 64

def SavedRegisters (owner s : State) : Prop :=
  let base := savedBase owner
  s.mem.read64 base = owner.readReg64 (r 29) ∧
  s.mem.read64 (base + 8) = resume owner ∧
  s.mem.read64 (base + 16) = owner.readReg64 (r 19) ∧
  s.mem.read64 (base + 24) = owner.readReg64 (r 20) ∧
  s.mem.read64 (base + 32) = owner.readReg64 (r 21) ∧
  s.mem.read64 (base + 40) = owner.readReg64 (r 22) ∧
  s.mem.read64 (base + 48) = owner.readReg64 (r 23) ∧
  s.mem.read64 (base + 56) = owner.readReg64 (r 24)

private theorem restore_base (owner : State) : localBase owner + 160#64 = savedBase owner := by
  unfold localBase savedBase
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem restore_pointer (owner : State) : savedBase owner + 64#64 = owner.sp := by
  exact BitVec.sub_add_cancel _ _

private theorem saved_alignment {api table socket deadline owner} {s : State}
    (entry : Entry api table socket deadline owner) (sp : s.sp = savedBase owner) :
    s.spAligned = true := by
  apply Discv5.Bucket.ARM64.sp_aligned
  rw [sp, savedBase, BitVec.toNat_sub_of_le]
  · have room := entry.stackRoom
    have align := entry.stackAlignment
    change (owner.sp.toNat - 64) % 16 = 0
    omega
  · have room := entry.stackRoom
    exact (BitVec.le_def).2 (by change 64 ≤ owner.sp.toNat; omega)

private theorem saved_reads {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (frame : Frame owner s)
    (sp : s.sp = savedBase owner) (offset : Nat) (fits : offset + 16 ≤ 64) :
    Reads owner s (s.sp + BitVec.ofNat 64 offset) 16 := by
  have base : savedBase owner = (stack owner).base + 240#64 := by
    change owner.sp - 64#64 = owner.sp - 304#64 + 240#64
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [sp, base, BitVec.add_assoc, show 240#64 = BitVec.ofNat 64 240 from rfl, ← BitVec.ofNat_add]
  exact stack_reads entry frame (240 + offset) 16 (by change 240 + offset + 16 ≤ 304; omega)

private theorem pair8 {owner s : State} {p : Address} (both : Reads owner s p 16) :
    s.mem.canRead p 8 = true ∧ s.mem.canRead (p + 8#64) 8 = true := by
  have permitted := both.2
  rw [show (16 : Nat) = 8 + 8 from rfl, Discv5.Copy.ARM64.canRead_split (p := 8)] at permitted
  exact Bool.and_eq_true_iff.mp permitted

def statusZero (s : State) : State := (s.writeReg64 .x0 0).advancePC
def localsReleased (s : State) : State :=
  ((statusZero s).writeReg64 .sp (s.sp + 160#64)).advancePC
def restored23 (s : State) : State :=
  (loadPair (localsReleased s) ((localsReleased s).sp + 48#64) (r 23) (r 24)).advancePC
def restored21 (s : State) : State :=
  (loadPair (restored23 s) ((localsReleased s).sp + 32#64) (r 21) (r 22)).advancePC
def restored19 (s : State) : State :=
  (loadPair (restored21 s) ((localsReleased s).sp + 16#64) (r 19) (r 20)).advancePC
def restoredLink (s : State) : State :=
  let t := restored19 s
  (loadPair (t.writeReg64 .sp (t.sp + 64#64)) t.sp (r 29) .lr).advancePC
def returned (s : State) : State := (restoredLink s).setPC ((restoredLink s).readReg64 .lr)

private theorem retire_pair {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (running : s.status = .Running) (sp : s.sp = savedBase owner)
    (slot : Slot) (pc : s.pc = pcAt owner.pc slot) (offset : Nat) (bounded : offset + 16 ≤ 64)
    (first second : Reg) (decoded : decode words[slot.val] =
      some (.ldp .W64 false first second (.Offset .sp (BitVec.ofNat 64 offset)))) :
    ∃ trace, Replay api owner socket s none trace []
      ((loadPair s (s.sp + BitVec.ofNat 64 offset) first second).advancePC) none ∧ trace.length = 1 := by
  have grant := saved_reads entry stable sp offset bounded
  have parts := pair8 grant
  apply arithmetic_step entry stable running slot pc decoded
  · constructor
    · intro p n seen
      change some (s.sp + BitVec.ofNat 64 offset, 16) = some (p, n) at seen
      rw [Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact grant
    · simp [observe]
  · exact load_offset owner.pc s _ first second (saved_alignment entry sp) parts.1 parts.2

theorem epilogue_replay {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (running : s.status = .Running) (sp : s.sp = localBase owner)
    (pc : s.pc = pcAt owner.pc ⟨72, by decide⟩) :
    ∃ trace, Replay api owner socket s none trace [] (returned s) none ∧ trace.length = 7 := by
  have p73 : (statusZero s).pc = pcAt owner.pc ⟨73, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  have p74 : (localsReleased s).pc = pcAt owner.pc ⟨74, by decide⟩ := by
    change (statusZero s).pc + 4#64 = _
    rw [p73]
    simp [pcAt, BitVec.add_assoc]
  have p75 : (restored23 s).pc = pcAt owner.pc ⟨75, by decide⟩ := by
    change (localsReleased s).pc + 4#64 = _
    rw [p74]
    simp [pcAt, BitVec.add_assoc]
  have p76 : (restored21 s).pc = pcAt owner.pc ⟨76, by decide⟩ := by
    change (restored23 s).pc + 4#64 = _
    rw [p75]
    simp [pcAt, BitVec.add_assoc]
  have p77 : (restored19 s).pc = pcAt owner.pc ⟨77, by decide⟩ := by
    change (restored21 s).pc + 4#64 = _
    rw [p76]
    simp [pcAt, BitVec.add_assoc]
  have p78 : (restoredLink s).pc = pcAt owner.pc ⟨78, by decide⟩ := by
    change (restored19 s).pc + 4#64 = _
    rw [p77]
    simp [pcAt, BitVec.add_assoc]
  have slotSP : (localsReleased s).sp = savedBase owner := by
    change s.sp + 160#64 = _
    rw [sp, restore_base]
  obtain ⟨a, runA, sizeA⟩ := arithmetic_step entry stable running ⟨72, by decide⟩ pc
    (by decide +kernel) (by simp [AccessLoan, observe])
    (show (program owner.pc).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s = statusZero s from rfl)
  obtain ⟨b, runB, sizeB⟩ := arithmetic_step (s := statusZero s) entry (frame_same_memory rfl stable) running ⟨73, by decide⟩ p73
    (by decide +kernel) (by simp [AccessLoan, observe])
    (show (program owner.pc).evalInst (.addSubImm .W64 .ADD .sp .sp 160 false) (statusZero s) = localsReleased s
      from Discv5.Bucket.ARM64.add_imm owner.pc (statusZero s) .sp .sp 160)
  obtain ⟨c, runC, sizeC⟩ := retire_pair (s := localsReleased s) entry (frame_same_memory rfl stable) running slotSP
    ⟨74, by decide⟩ p74 48 (by decide) (r 23) (r 24) (by decide +kernel)
  obtain ⟨d, runD, sizeD⟩ := retire_pair (s := restored23 s) entry (frame_same_memory rfl stable) running slotSP
    ⟨75, by decide⟩ p75 32 (by decide) (r 21) (r 22) (by decide +kernel)
  obtain ⟨e, runE, sizeE⟩ := retire_pair (s := restored21 s) entry (frame_same_memory rfl stable) running slotSP
    ⟨76, by decide⟩ p76 16 (by decide) (r 19) (r 20) (by decide +kernel)
  let t := restored19 s
  have tFrame : Frame owner t := frame_same_memory rfl stable
  have tSP : t.sp = savedBase owner := slotSP
  have grant : Reads owner t t.sp 16 := by
    have ok := saved_reads entry tFrame tSP 0 (by decide)
    change Reads owner t (t.sp + 0#64) 16 at ok
    simpa only [BitVec.add_zero] using ok
  have parts := pair8 grant
  have restore : (program owner.pc).evalInst (.ldp .W64 false (r 29) .lr (.PostIndex .sp 64)) t =
      restoredLink s := by
    change (if !t.spAligned then _ else _) = _
    rw [saved_alignment entry tSP]
    change (if !(t.mem.canRead t.sp 8 && t.mem.canRead (t.sp + 8#64) 8) then _ else _) = _
    rw [parts.1, parts.2]
    rfl
  obtain ⟨f, runF, sizeF⟩ := arithmetic_step entry tFrame running ⟨77, by decide⟩ p77 (by decide +kernel)
    (by
      constructor
      · intro ptr n access
        change some (t.sp, 16) = some (ptr, n) at access
        rw [Option.some.injEq, Prod.mk.injEq] at access
        obtain ⟨rfl, rfl⟩ := access
        exact grant
      · simp [observe]) restore
  obtain ⟨g, runG, sizeG⟩ := arithmetic_step (s := restoredLink s) entry (frame_same_memory rfl stable) running
    ⟨78, by decide⟩ p78 (by decide +kernel) (by simp [AccessLoan, observe])
    (show (program owner.pc).evalInst (.ret .lr) (restoredLink s) = returned s from rfl)
  exact ⟨_, (((((runA.append runB).append runC).append runD).append runE).append runF).append runG,
    by simp only [List.length_append, sizeA, sizeB, sizeC, sizeD, sizeE, sizeF, sizeG]⟩

structure Returned (owner s : State) : Prop where
  pc : s.pc = resume owner
  stackPointer : s.sp = owner.sp
  running : s.status = .Running
  status : s.readReg64 .x0 = 0
  restored19 : s.readReg64 (r 19) = owner.readReg64 (r 19)
  restored20 : s.readReg64 (r 20) = owner.readReg64 (r 20)
  restored21 : s.readReg64 (r 21) = owner.readReg64 (r 21)
  restored22 : s.readReg64 (r 22) = owner.readReg64 (r 22)
  restored23 : s.readReg64 (r 23) = owner.readReg64 (r 23)
  restored24 : s.readReg64 (r 24) = owner.readReg64 (r 24)
  restored29 : s.readReg64 (r 29) = owner.readReg64 (r 29)
  frame : Frame owner s

set_option maxHeartbeats 9000000 in
/-- Both event paths converge here. The only remaining memory operations
are reads of the caller's save area. -/
theorem return_from_status {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (running : s.status = .Running) (sp : s.sp = localBase owner)
    (pc : s.pc = pcAt owner.pc ⟨72, by decide⟩) (saved : SavedRegisters owner s) :
    ∃ out trace, Replay api owner socket s none trace [] out none ∧ trace.length = 7 ∧
      out.mem = s.mem ∧ Returned owner out := by
  obtain ⟨trace, run, work⟩ := epilogue_replay entry stable running sp pc
  have released : (localsReleased s).sp = savedBase owner := by
    change s.sp + 160#64 = _
    rw [sp, restore_base]
  obtain ⟨fp, link, r19, r20, r21, r22, r23, r24⟩ := saved
  refine ⟨returned s, trace, run, work, rfl, ⟨?_, ?_, running, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    frame_same_memory rfl stable⟩⟩
  · change s.mem.read64 ((localsReleased s).sp + 8#64) = _
    rw [released]
    exact link
  · change (localsReleased s).sp + 64#64 = _
    rw [released, restore_pointer]
  · change s.mem.read64 ((localsReleased s).sp + 16#64) = _
    rw [released]
    exact r19
  · change s.mem.read64 ((localsReleased s).sp + 16#64 + 8#64) = _
    rw [released, BitVec.add_assoc]
    change s.mem.read64 (savedBase owner + 24#64) = _
    exact r20
  · change s.mem.read64 ((localsReleased s).sp + 32#64) = _
    rw [released]
    exact r21
  · change s.mem.read64 ((localsReleased s).sp + 32#64 + 8#64) = _
    rw [released, BitVec.add_assoc]
    change s.mem.read64 (savedBase owner + 40#64) = _
    exact r22
  · change s.mem.read64 ((localsReleased s).sp + 48#64) = _
    rw [released]
    exact r23
  · change s.mem.read64 ((localsReleased s).sp + 48#64 + 8#64) = _
    rw [released, BitVec.add_assoc]
    change s.mem.read64 (savedBase owner + 56#64) = _
    exact r24
  · change s.mem.read64 (localsReleased s).sp = _
    rw [released]
    exact fp

end Discv5.ShellReceive.ARM64.Windows
