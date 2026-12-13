import Proofs.Discv5ShellReceiveX86_64WindowsWinsock
import Proofs.Discv5ShellReceiveX86_64WindowsClock
import Proofs.Discv5ShellReceiveX86_64WindowsError

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged writeN_outside read_write_word read_written_byte spillAddress)

open Discv5.ShellNow.X86_64.Windows (Completion homeWrites_frame)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private def stackOperand (disp : Val) : Operand := .mem {base := some .rsp, disp := disp}
private def readDescriptor : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rbx}), 3⟩
private def storeDescriptor : Instr := ⟨.mov .q (stackOperand 184) (.reg .rax), 8⟩
private def storePollFlags : Instr := ⟨.mov .d (stackOperand 192) (.imm 256), 11⟩
private def pointToPoll : Instr := ⟨.lea .q .rcx {base := some .rsp, disp := 184}, 8⟩
private def loadPollCount : Instr := ⟨.mov .d (.reg .rdx) (.imm 1), 5⟩

def pollInstructions : List Instr := [readDescriptor, storeDescriptor, storePollFlags, pointToPoll, loadPollCount]

def pollState (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => step pollInstructions[n]! (pollState s n)

private def pollOffsets : List Nat := [61, 64, 72, 83, 91, 96]

private theorem poll_layout (s : Cpu) (live : s.ms = none) (n : Nat) (fit : n ≤ 5) :
    let t := pollState s n
    let descriptor := s.mem.readSize .q s.regs.rbx
    let descMemory := s.mem.writeSize .q (s.regs.rsp + 184) descriptor
    let flagsMemory := descMemory.writeSize .d (s.regs.rsp + 192) 256
    t.ms = none ∧ t.rip = s.rip + BitVec.ofNat 64 (pollOffsets[n]! - 61) ∧
      t.mem = (if n < 2 then s.mem else if n < 3 then descMemory else flagsMemory) ∧
      t.regs = {s.regs with
        rax := if n = 0 then s.regs.rax else descriptor
        rcx := if n < 4 then s.regs.rcx else s.regs.rsp + 184
        rdx := if n < 5 then s.regs.rdx else 1} := by
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [pollState, pollInstructions, readDescriptor, storeDescriptor, storePollFlags, pointToPoll,
      loadPollCount, stackOperand, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem,
      Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, full, Ea.addr, Ea.offset,
      pollOffsets, BitVec.add_assoc]

theorem local_address (owner : Cpu) (off : Nat) :
    localBase owner + BitVec.ofNat 64 off = (stack owner).base + BitVec.ofNat 64 (56+off) := by
  rw [BitVec.ofNat_add]
  change owner.regs.rsp - 248#64 + BitVec.ofNat 64 off =
    owner.regs.rsp - 304#64 + (56#64 + BitVec.ofNat 64 off)
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [← BitVec.add_assoc (-304#64)]
  rfl

private theorem local_byte {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) {off width j : Nat}
    (fits : off + width ≤ 248) (valid : j < width) :
    (stack owner).Contains (localBase owner + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [local_address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stack_offset entry (by omega)

theorem local_write {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (off width : Nat) (fits : off + width ≤ 248) :
    Writes g owner (localBase owner + BitVec.ofNat 64 off) width := by
  have allowed : stack owner ∈ ownerWrites owner := by simp [ownerWrites]
  exact ⟨fun j h => ⟨stack owner, allowed, local_byte entry fits h⟩,
    fun j h => entry.writes _ allowed _ (local_byte entry fits h)⟩

theorem local_read {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (off width : Nat) (fits : off + width ≤ 248) :
    Reads g owner (localBase owner + BitVec.ofNat 64 off) width := by
  have allowed : stack owner ∈ ownerReads owner := by simp [ownerReads]
  exact ⟨fun j h => ⟨stack owner, allowed, local_byte entry fits h⟩,
    fun j h => entry.reads _ (by simp) _ (local_byte entry fits h)⟩

private theorem poll_frame {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner) (n : Nat) (fit : n ≤ 5) :
    Frame owner (pollState s n) := by
  intro a outside
  obtain ⟨_, _, mem, _⟩ := poll_layout s live n fit
  rw [mem]
  let value := s.mem.readSize .q s.regs.rbx
  let descriptor := (s.mem.writeSize .q (s.regs.rsp + 184) value)
  have desc : descriptor.read a = s.mem.read a := by
    change (s.mem.writeN (s.regs.rsp + 184#64) value 8).read a = _
    apply writeN_outside
    intro j hj same
    rw [sp] at same
    exact outside (stack owner) (by simp [ownerWrites])
      (same ▸ local_byte entry (off := 184) (width := 8) (by decide) hj)
  have flags : (descriptor.writeSize .d (s.regs.rsp + 192) 256).read a = descriptor.read a := by
    change (descriptor.writeN (s.regs.rsp + 192#64) _ 4).read a = _
    apply writeN_outside
    intro j hj same
    rw [sp] at same
    exact outside (stack owner) (by simp [ownerWrites])
      (same ▸ local_byte entry (off := 192) (width := 4) (by decide) hj)
  split
  · exact stable a outside
  · split
    · exact desc.trans (stable a outside)
    · exact flags.trans (desc.trans (stable a outside))

private theorem poll_site (n : Fin 5) :
    let slot : Fin chunks.length := ⟨20 + n.val, by change 20 + n.val < 82; have := n.isLt; omega⟩
    (∀ base, (Site.wrapper slot).pc base = base + BitVec.ofNat 64 pollOffsets[n.val]!) ∧
      decode (Site.wrapper slot).encoding = some pollInstructions[n.val]! := by
  intro slot
  have casesN : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 ∨ n.val = 3 ∨ n.val = 4 := by have := n.isLt; omega
  obtain ⟨n, fit⟩ := n
  rcases casesN with rfl | rfl | rfl | rfl | rfl <;> exact ⟨fun _ => rfl, rfl⟩

private theorem poll_setup_loan {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (live : s.ms = none)
    (sp : s.regs.rsp = localBase owner) (contextPtr : s.regs.rbx = (context owner).base)
    (n : Nat) (fits : n < 5) : AccessLoan g owner (pollState s n) pollInstructions[n]! := by
  obtain ⟨_, _, _, regs⟩ := poll_layout s live n (by omega)
  have contextRead : Reads g owner (context owner).base 8 := by
    have v := entry.regionsValid (context owner) (by simp [stableData])
    refine ⟨fun j hj => ⟨context owner, by simp [ownerReads], ?_⟩,
      fun j hj => entry.reads _ (by simp [stableData]) _
        (offset_in v (i := j) (by change j < 64; omega))⟩
    exact offset_in v (by change j < 64; omega)
  have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases casesN with rfl | rfl | rfl | rfl | rfl <;>
    simp [AccessLoan, observe, Discv5.ShellReceive.X86_64.Linux.observe, pollInstructions,
      readDescriptor, storeDescriptor, storePollFlags, pointToPoll, loadPollCount, stackOperand,
      Ea.addr, Ea.offset, Size.bytes, Regs.get, regs, sp, contextPtr]
  · exact contextRead
  · exact local_write entry 184 8 (by decide)
  · exact local_write entry 192 4 (by decide)

def pollTrace (s : Cpu) (n : Nat) : List Trace :=
  (List.range n).map (fun i => .nativeInstruction (observe (pollState s i) pollInstructions[i]!))

theorem poll_setup {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (contextPtr : s.regs.rbx = (context owner).base)
    (pc : s.rip = owner.rip + 61#64) (n : Nat) (fit : n ≤ 5) :
    Replay g api owner socket s none (pollTrace s n) [] (pollState s n) none := by
  induction n with
  | zero => exact .done _ _
  | succ n ih =>
    let slot : Fin chunks.length := ⟨20+n, by change 20+n < 82; omega⟩
    have shape := poll_site ⟨n, by omega⟩
    change (∀ base, (Site.wrapper slot).pc base = base + BitVec.ofNat 64 pollOffsets[n]!) ∧
      decode (Site.wrapper slot).encoding = some pollInstructions[n]! at shape
    obtain ⟨running, cur, _, _⟩ := poll_layout s live n (by omega)
    have nextPC : (pollState s n).rip = (Site.wrapper slot).pc owner.rip := by
      rw [cur, pc, shape.1, BitVec.add_assoc, show 61#64 = BitVec.ofNat 64 61 from rfl, ← BitVec.ofNat_add]
      have lower : 61 ≤ pollOffsets[n]! := by
        have which : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases which with rfl | rfl | rfl | rfl | rfl <;> decide
      rw [Nat.add_sub_of_le lower]
    have body : (⟨owner.rip, Windows.body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
    have loaded := stable_loaded entry (poll_frame entry stable live sp n (by omega)) body entry.wrapper
    have next := retire_wrapper (error := none) entry loaded slot running nextPC shape.2
      (poll_setup_loan entry live sp contextPtr n (by omega))
    simpa [pollTrace, List.range_succ, pollState] using (ih (by omega)).append next

theorem local_above_link {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) {off j : Nat} (fit : off + j < 248) :
    ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains
      (localBase owner + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have room := entry.stackRoom
  have limit := owner.regs.rsp.isLt
  have lo : (localBase owner).toNat = owner.regs.rsp.toNat - 248 := by
    unfold localBase
    exact BitVec.toNat_sub_of_le (by change 248 ≤ owner.regs.rsp.toNat; omega)
  have link : (localBase owner - 8#64).toNat = owner.regs.rsp.toNat - 256 := by
    rw [localBase, BitVec.sub_sub]
    exact BitVec.toNat_sub_of_le (by change 256 ≤ owner.regs.rsp.toNat; omega)
  have offNat : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have jNat : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  intro h
  rcases h with ⟨_, top⟩
  change (localBase owner + BitVec.ofNat 64 off + BitVec.ofNat 64 j).toNat <
    (localBase owner - 8#64).toNat + 8 at top
  rw [BitVec.toNat_add, BitVec.toNat_add, lo, link, offNat, jNat,
    Nat.mod_eq_of_lt (by omega : owner.regs.rsp.toNat - 248 + off < 2^64),
    Nat.mod_eq_of_lt (by omega : owner.regs.rsp.toNat - 248 + off + j < 2^64)] at top
  omega

theorem saved_byte_above_local (owner : Cpu) {k j offset i : Nat}
    (kf : k < 6) (jf : j < 8) (fit : offset+i < 200) :
    spillAddress owner (k+1) + BitVec.ofNat 64 j ≠
      localBase owner + BitVec.ofNat 64 offset + BitVec.ofNat 64 i := by
  let off := 8 * (k + 1)
  have size : off ≤ 48 := by dsimp [off]; omega
  have diff : 248 = off + (248-off) := by omega
  have bits : 248#64 = BitVec.ofNat 64 off + BitVec.ofNat 64 (248-off) := by
    rw [← BitVec.ofNat_add, ← diff]
  have addr : spillAddress owner (k+1) = localBase owner + BitVec.ofNat 64 (248-off) := by
    unfold spillAddress localBase
    change owner.regs.rsp - BitVec.ofNat 64 off = owner.regs.rsp - (248#64) + _
    rw [bits, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [addr]
  intro same
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
  have natural := congrArg BitVec.toNat ((BitVec.add_right_inj (localBase owner)).mp same)
  simp only [BitVec.toNat_ofNat] at natural
  rw [Nat.mod_eq_of_lt (by omega : 248-off+j < 2^64),
    Nat.mod_eq_of_lt (by omega : offset+i < 2^64)] at natural
  omega

theorem saved_byte_outside_call {g api table socket deadline owner} {child : Cpu}
    (entry : Entry g api table socket deadline owner)
    (sp : child.regs.rsp = localBase owner - 8#64) {k j : Nat} (kf : k < 6) (jf : j < 8) :
    ¬(⟨localBase owner - 8#64, 8⟩ : Region).Contains (spillAddress owner (k+1) + BitVec.ofNat 64 j) := by
  intro inside
  have before := inside.2
  change (spillAddress owner (k+1) + BitVec.ofNat 64 j).toNat < (localBase owner - 8#64).toNat + 8 at before
  rw [← sp] at before
  have after := saved_above_call entry sp kf jf
  omega

/-- The setup and linker thunk preserve the Windows poll arguments and grant
the native call access to the exact WSAPOLLFD fields and ABI home area. -/
theorem poll_enter {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (contextPtr : s.regs.rbx = (context owner).base) (pc : s.rip = owner.rip + 61#64)
    (saved : SavedRegisters owner s) :
    let before := pollState s 5
    let child := enterCallState before (Winsock.poll.site.pc owner.rip) (owner.rip + Winsock.poll.returnOffset)
    let out := child.setRip (Winsock.poll.address api)
    Replay g api owner socket s none
      (pollTrace s 5 ++ [.nativeInstruction (observe before ⟨.call (.rel Winsock.poll.displacement), 5⟩),
        .nativeInstruction (observe child Winsock.poll.thunk)]) [] out none ∧
      out.ms = none ∧ out.rip = Winsock.poll.address api ∧
      out.regs.rsp = localBase owner - 8#64 ∧ resume out = owner.rip + Winsock.poll.returnOffset ∧
      Frame owner out ∧ pollLoan g owner out ∧
      (pollCall out).record = localBase owner + 184#64 ∧ (pollCall out).count = 1 ∧
      (pollCall out).timeout = s.regs.r8.truncate 32 ∧
      (pollCall out).descriptor = s.mem.readSize .q (context owner).base ∧
      (pollCall out).events = 0x0100 ∧ SavedRegisters owner out ∧
      out.regs.r12 = s.regs.r12 ∧ out.regs.rbp = s.regs.rbp ∧ out.regs.r14 = s.regs.r14 ∧
      out.regs.rbx = s.regs.rbx := by
  obtain ⟨isLive, ips, recordMem, regs⟩ := poll_layout s live 5 (by decide)
  have stackEq : (pollState s 5).regs.rsp = localBase owner := by simp [regs, sp]
  have callPC : (pollState s 5).rip = (Site.wrapper Winsock.poll.callSlot).pc owner.rip := by
    rw [ips, pc, BitVec.add_assoc]
    rfl
  obtain ⟨call, childLive, childPC, childSP, link, frame, home, callMem⟩ :=
    winsock_call (pending := none) entry (poll_frame entry stable live sp 5 (by decide))
      .poll isLive stackEq callPC
  let b := pollState s 5
  let c := (enterCallState b (Winsock.poll.site.pc owner.rip)
    (owner.rip + Winsock.poll.returnOffset)).setRip (Winsock.poll.address api)
  have record : (pollCall c).record = localBase owner + 184#64 := by
    change b.regs.rcx = _
    simp [b, regs, sp]
  have count : (pollCall c).count = 1 := by
    change b.regs.rdx.truncate 32 = _
    simp [b, regs]
  have timeout : (pollCall c).timeout = s.regs.r8.truncate 32 := by
    change b.regs.r8.truncate 32 = _
    simp [b, regs]
  have grant : pollLoan g owner c := by
    refine ⟨home, ?_, ?_⟩
    · rw [record]
      exact local_read entry 184 10 (by decide)
    · rw [record, BitVec.add_assoc]
      exact local_write entry 194 2 (by decide)
  let loc := localBase owner
  let descMem := s.mem.writeSize .q (loc + 184) (s.mem.readSize .q s.regs.rbx)
  let readyMem := descMem.writeSize .d (loc + 192) 256
  have beforeMem : b.mem = readyMem := by simpa [b, loc, descMem, readyMem, sp] using recordMem
  have descriptor : (pollCall c).descriptor = s.mem.readSize .q (context owner).base := by
    change c.mem.readSize .q (pollCall c).record = _
    rw [record]
    calc
      _ = b.mem.readSize .q (loc + 184) := read_word_unchanged _ fun j jf =>
        callMem _ (local_above_link entry (off := 184) (by omega : 184 + j < 248))
      _ = descMem.readSize .q (loc + 184) := by
        rw [beforeMem]
        apply read_word_unchanged
        intro j jf
        apply writeN_outside
        intro k kf overlap
        change k < 4 at kf
        have same : BitVec.ofNat 64 (184 + j) = BitVec.ofNat 64 (192 + k) := by
          simpa only [BitVec.add_assoc, BitVec.ofNat_add] using (BitVec.add_right_inj loc).mp (by
            simpa only [BitVec.add_assoc] using overlap)
        have n := congrArg BitVec.toNat same
        simp only [BitVec.toNat_ofNat] at n
        rw [Nat.mod_eq_of_lt (by omega : 184+j < 2^64), Nat.mod_eq_of_lt (by omega : 192+k < 2^64)] at n
        omega
      _ = _ := by
        rw [← contextPtr]
        exact read_write_word _ _ _
  have events : (pollCall c).events = 0x0100 := by
    change (c.mem.readSize .w ((pollCall c).record + 8)).truncate 16 = _
    rw [record, BitVec.add_assoc]
    change (c.mem.readN (loc + 192) 2).truncate 16 = _
    have same : c.mem.readN (loc + 192) 2 = readyMem.readN (loc + 192) 2 := by
      apply Mem.readN_congr
      intro j jf
      rw [← beforeMem]
      exact callMem _ (local_above_link entry (off := 192) (by omega : 192 + j < 248))
    rw [same]
    have lo : readyMem.read (loc + 192) = 0 := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        read_written_byte descMem (loc + 192) 256 4 0 (by decide) (by decide)
    have hi : readyMem.read ((loc + 192) + 1) = 1 :=
      read_written_byte descMem (loc + 192) 256 4 1 (by decide) (by decide)
    simp [Mem.readN]
    calc
      _ = (1#8).setWidth 16 <<< 8 ||| (readyMem.read (loc + 192)).setWidth 16 :=
        congrArg (fun h : BitVec 8 => h.setWidth 16 <<< 8 ||| (readyMem.read (loc + 192)).setWidth 16) hi
      _ = _ := congrArg (fun l : BitVec 8 => (1#8).setWidth 16 <<< 8 ||| l.setWidth 16) lo
  have kept : SavedRegisters owner c := by
    intro k kf
    apply Eq.trans _ (saved k kf)
    apply read_word_unchanged
    intro j jf
    let a := spillAddress owner (k+1) + BitVec.ofNat 64 j
    change c.mem.read a = s.mem.read a
    rw [callMem a (saved_byte_outside_call entry childSP kf jf), beforeMem]
    have flags : readyMem.read a = descMem.read a := by
      apply writeN_outside
      intro i fit eq
      change i < 4 at fit
      exact saved_byte_above_local owner kf jf (offset := 192) (by omega) eq
    have fd : descMem.read a = s.mem.read a := by
      apply writeN_outside
      intro i fit eq
      change i < 8 at fit
      exact saved_byte_above_local owner kf jf (offset := 184) (by omega) eq
    exact flags.trans fd
  have r12 : c.regs.r12 = s.regs.r12 := by change b.regs.r12 = _; simp [b, regs]
  have rbp : c.regs.rbp = s.regs.rbp := by change b.regs.rbp = _; simp [b, regs]
  have r14 : c.regs.r14 = s.regs.r14 := by change b.regs.r14 = _; simp [b, regs]
  have rbx : c.regs.rbx = s.regs.rbx := by change b.regs.rbx = _; simp [b, regs]
  exact ⟨(poll_setup entry stable live sp contextPtr pc 5 (by decide)).append call,
    childLive, childPC, childSP, link, frame, grant, record, count, timeout, descriptor, events, kept, r12, rbp, r14, rbx⟩

theorem poll_native_return {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (sp : s.regs.rsp = localBase owner)
    (contextPtr : s.regs.rbx = (context owner).base) (pc : s.rip = owner.rip + 61#64)
    (ms : Nat) (timeout : (s.regs.r8.truncate 32).toNat = ms) (bounded : ms ≤ maxPollInterval)
    (registers : Completion) (completion : PollCompletion) (saved : SavedRegisters owner s) :
    ∃ (out : Cpu) (trace : List Trace) (args : PollCall),
      Replay g api owner socket s none trace [.poll args completion registers] out completion.lastError ∧
      args.arguments socket ms ∧ trace.length = 8 ∧ out.ms = none ∧
      out.rip = (Site.wrapper ⟨26, by decide⟩).pc owner.rip ∧
      out.regs.rsp = localBase owner ∧ out.regs.rax.truncate 32 = completion.status ∧
      Frame owner out ∧ SavedRegisters owner out ∧ out.regs.r12 = s.regs.r12 ∧
      out.regs.rbp = s.regs.rbp ∧ out.regs.r14 = s.regs.r14 ∧ out.regs.rbx = s.regs.rbx ∧
      out.flags.df = s.flags.df := by
  let before := pollState s 5
  let child := enterCallState before (Winsock.poll.site.pc owner.rip) (owner.rip + Winsock.poll.returnOffset)
  let call := child.setRip (Winsock.poll.address api)
  obtain ⟨steps, running, here, childSP, link, frame, grant, record, count, milliseconds, desc, events, callSaved, r12, rbp, r14, rbx⟩ :=
    poll_enter entry stable live sp contextPtr pc saved
  have descWord : s.mem.readSize .q (context owner).base = socket.descriptor.toBitVec := by
    rw [← entry.descriptor]
    change s.mem.readSize .q (context owner).base = owner.mem.readSize .q (context owner).base
    apply read_word_unchanged
    intro j jf
    apply stable
    intro target wt
    apply entry.immutable (context owner) (by simp [stableData]) target wt
    have valid := entry.regionsValid (context owner) (by simp [stableData])
    exact offset_in valid (by change j < 64; omega)
  have args : (pollCall call).arguments socket ms := by
    refine ⟨count, ?_, bounded, desc.trans descWord, events⟩
    change (pollCall call).timeout = s.regs.r8.truncate 32 at milliseconds
    rw [milliseconds, timeout]
  let out := nativeReturn registers completion.status (pollMemory completion call) call
  have apiStep : Replay g api owner socket call none
      [.poll call.rip (pollCall call) (homeOffsets registers)]
      [.poll (pollCall call) completion registers] out completion.lastError :=
    .poll registers completion running here link childSP args grant (.done _ _)
  have retSP : out.regs.rsp = localBase owner := by
    change call.regs.rsp + 8#64 = _
    rw [childSP]
    exact BitVec.sub_add_cancel _ _
  have retStatus : out.regs.rax.truncate 32 = completion.status := by
    change (registers.rax.extractLsb' 32 32 ++ completion.status).truncate 32 = _
    generalize registers.rax.extractLsb' 32 32 = hi
    generalize completion.status = lo
    bv_decide
  have retFrame : Frame owner out := by
    intro a outside
    change (registers.writeHome call.regs.rsp (pollMemory completion call)).read a = _
    rw [homeWrites_frame]
    · cases flags : completion.revents with
      | none =>
          change Frame owner call at frame
          simpa [pollMemory, flags] using frame a outside
      | some bits =>
          simp only [pollMemory, flags, Option.elim_some]
          have unchanged : ((call.mem.writeSize .w ((pollCall call).record + 10)
            (bits.zeroExtend 64)).read a) = call.mem.read a := by
            apply writeN_outside
            intro j jf same
            obtain ⟨region, member, covers⟩ := grant.2.2.1 j jf
            exact outside _ member (same ▸ covers)
          rw [unchanged]
          exact frame a outside
    · intro j same
      obtain ⟨region, member, covers⟩ := grant.1.2.1 j.val j.isLt
      exact outside _ member (same ▸ covers)
  change (pollCall call).record = localBase owner + 184#64 at record
  have reventAddress : (pollCall call).record + 10#64 = localBase owner + 194#64 := by
    rw [record, BitVec.add_assoc]
    rfl
  have outSaved : SavedRegisters owner out := by
    intro k kf
    apply Eq.trans _ (callSaved k kf)
    apply read_word_unchanged
    intro j jf
    let a := spillAddress owner (k+1) + BitVec.ofNat 64 j
    change (registers.writeHome call.regs.rsp (pollMemory completion call)).read a = call.mem.read a
    rw [homeWrites_frame]
    · cases bits : completion.revents with
      | none => simp [pollMemory, bits]
      | some flags =>
        simp only [pollMemory, bits, Option.elim_some]
        change ((call.mem.writeSize .w ((pollCall call).record + 10#64) (flags.zeroExtend 64)).read a) = _
        rw [reventAddress]
        apply writeN_outside
        intro i fit eq
        change i < 2 at fit
        exact saved_byte_above_local owner kf jf (offset := 194) (by omega) eq
    · intro i eq
      change a = call.regs.rsp + 8#64 + BitVec.ofNat 64 i.val at eq
      rw [childSP, BitVec.sub_add_cancel] at eq
      apply saved_byte_above_local owner kf jf (offset := 0) (i := i.val) (by have := i.isLt; omega)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq
  have direction : out.flags.df = s.flags.df := by
    change (pollState s 5).flags.df = _
    simp [pollState, pollInstructions, readDescriptor, storeDescriptor, storePollFlags, pointToPoll,
      loadPollCount, stackOperand, step, live, Cpu.stopped, wellFormed2, Operand.isMem, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.writeMem, Regs.get, Regs.set]
  refine ⟨out, _, pollCall call, steps.append apiStep, args, ?_, running, link, retSP, retStatus,
    retFrame, outSaved, r12, rbp, r14, rbx, direction⟩
  simp [pollTrace]

private def clearResult : Instr := ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
def compareFailure : Instr := ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩
private def jumpFailure : Instr := ⟨.jcc .e 166, 6⟩
private def testTimeout : Instr := ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩
private def jumpTimeout : Instr := ⟨.jcc .e 134, 6⟩

private theorem clear_result (s : Cpu) (live : s.ms = none) :
    step clearResult s = {s with
      regs := {s.regs with r13 := 0}
      flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 3} := by
  simp [clearResult, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
    Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get,
    Regs.set, Value.writeView, Value.trunc, Size.mask, Cpu.undefBit, Oracle.draw]

theorem cmp_failure (s : Cpu) (live : s.ms = none) :
    step compareFailure s = {s with
      flags := Flags.sub .d (s.getReg .d .rax) (Value.trunc .d (-1)) s.flags
      rip := s.rip + 3} := by
  simp [compareFailure, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Regs.get]

private theorem test_timeout (s : Cpu) (live : s.ms = none) :
    step testTimeout s = {s with
      flags := Flags.logic .d (Value.trunc .d ((s.getReg .d .rax) &&& (s.getReg .d .rax)))
        (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 2} := by
  simp [testTimeout, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Regs.get, Cpu.undefBit, Oracle.draw]

theorem failure_taken (word : Val) (flags : Flags) :
    Cc.e.eval (Flags.sub .d (Value.trunc .d word) (Value.trunc .d (-1)) flags) = (word.truncate 32 == -1) := by
  simp [Cc.eval, Flags.sub, Flags.subResult, Flags.fromResult, Value.uval, Value.isZero,
    Value.trunc, Size.mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_add_neg]
  rw [BitVec.and_assoc, BitVec.and_self, lowWord_mask ((word &&& 4294967295#64) + -4294967295#64)]
  change (BitVec.setWidth 32 ((word &&& 4294967295#64) + -4294967295#64)).zeroExtend 64 = 0#64 ↔
    word.truncate 32 = 4294967295#32
  rw [BitVec.setWidth_add _ _ (by decide), lowWord_mask word]
  simp only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  change ((word.truncate 32) + 1#32).zeroExtend 64 = 0#64 ↔ word.truncate 32 = 4294967295#32
  constructor
  · intro eq
    have eq32 := congrArg (BitVec.setWidth 32) eq
    simp only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq] at eq32
    have shifted := congrArg (· - 1#32) eq32
    change word.truncate 32 + 1#32 - 1#32 = 4294967295#32 at shifted
    rw [BitVec.add_sub_cancel] at shifted
    exact shifted
  · intro eq
    rw [eq]
    rfl

private theorem timeout_taken (word : Val) (af : Bool) (flags : Flags) :
    Cc.e.eval (Flags.logic .d word af flags) = (word.truncate 32 == 0) := by
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.uval, Value.isZero,
    Value.trunc, Size.mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  rw [lowWord_mask]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using
      congrArg BitVec.toNat h
  · intro h
    change (word.truncate 32).zeroExtend 64 = _
    rw [show word.truncate 32 = 0 from h]
    rfl

theorem poll_branch_step {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (slot : Fin chunks.length) (live : s.ms = none) (pc : s.rip = (Site.wrapper slot).pc owner.rip)
    (i : Instr) (decoded : decode (Site.wrapper slot).encoding = some i)
    (read : (observe s i).read = none) (write : (observe s i).write = none) (pending : Option UInt32) :
    Replay g api owner socket s pending [.nativeInstruction (observe s i)] [] (step i s) pending := by
  have body : (⟨owner.rip, Windows.body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
  exact retire_wrapper (error := pending) entry (stable_loaded entry stable body entry.wrapper)
    slot live pc decoded (by
      constructor <;> intro p n seen
      · rw [read] at seen; contradiction
      · rw [write] at seen; contradiction)

theorem poll_target_canonical {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (off : Nat) (fits : off < body.length) :
    canonical (owner.rip + BitVec.ofNat 64 off) = true := by
  let region : Region := ⟨owner.rip, body.length⟩
  have code : region ∈ linkedCode owner := by simp [region, linkedCode, codeRegions]
  exact (entry.execute region code _ (offset_in (entry.regionsValid region (by simp [code])) fits)).2

def pollContinuation : PollCompletion → Fin chunks.length
  | .failed .. => ⟨68, by decide⟩
  | .timedOut => ⟨61, by decide⟩
  | .signaled .. => ⟨31, by decide⟩

theorem poll_dispatch {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (pc : s.rip = (Site.wrapper ⟨26, by decide⟩).pc owner.rip)
    (c : PollCompletion) (status : s.regs.rax.truncate 32 = c.status) :
    ∃ (out : Cpu) (trace : List Trace),
      Replay g api owner socket s c.lastError trace [] out c.lastError ∧
      out.rip = (Site.wrapper (pollContinuation c)).pc owner.rip ∧
      trace.length = (if c.status = -1 then 3 else 5) ∧
      out.ms = none ∧ out.regs = {s.regs with r13 := 0} ∧ out.mem = s.mem ∧ out.flags.df = s.flags.df := by
  let a := step clearResult s
  let b := step compareFailure a
  let d := step jumpFailure b
  let e := step testTimeout d
  let f := step jumpTimeout e
  have layout (v : Cpu) (mem : v.mem = s.mem) : Frame owner v := by
    intro p outside
    rw [mem]
    exact stable p outside
  have aState : a = _ := clear_result s live
  have aLive : a.ms = none := by rw [aState]; exact live
  have aMem : a.mem = s.mem := by rw [aState]
  have aReg : a.regs = {s.regs with r13 := 0} := by rw [aState]
  have aPC : a.rip = (Site.wrapper ⟨27, by decide⟩).pc owner.rip := by
    rw [aState, pc]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have bState : b = _ := cmp_failure a aLive
  have bLive : b.ms = none := by rw [bState]; exact aLive
  have bMem : b.mem = s.mem := by rw [bState]; exact aMem
  have bReg : b.regs = {s.regs with r13 := 0} := by rw [bState]; exact aReg
  have bPC : b.rip = (Site.wrapper ⟨28, by decide⟩).pc owner.rip := by
    rw [bState, aPC]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have failure : Cc.e.eval b.flags = (c.status == -1) := by
    rw [bState]
    change Cc.e.eval (Flags.sub .d (Value.trunc .d a.regs.rax) (Value.trunc .d (-1)) a.flags) = _
    rw [failure_taken, aReg, status]
  have errorCanon : canonical (b.rip + 6 + 166) = true := by
    rw [bPC]
    simp only [Site.pc, BitVec.add_assoc]
    exact poll_target_canonical entry 279 (by decide)
  have dState : d = {b with rip := if c.status == -1 then b.rip + 6 + 166 else b.rip + 6} := by
    change step jumpFailure b = _
    rw [jumpFailure, step_jcc .e 166 bLive (fun _ => errorCanon), failure]
    rfl
  have dLive : d.ms = none := by rw [dState]; exact bLive
  have dMem : d.mem = s.mem := by rw [dState]; exact bMem
  have dReg : d.regs = {s.regs with r13 := 0} := by rw [dState]; exact bReg
  have dDF : d.flags.df = s.flags.df := by
    rw [dState, bState, aState]
    rfl
  have replayA := poll_branch_step entry stable ⟨26, by decide⟩ live pc clearResult
    (by decide +kernel) rfl rfl c.lastError
  have replayB := poll_branch_step entry (layout a aMem) ⟨27, by decide⟩ aLive aPC compareFailure
    (by decide +kernel) rfl rfl c.lastError
  have replayD := poll_branch_step entry (layout b bMem) ⟨28, by decide⟩ bLive bPC jumpFailure
    (by decide +kernel) rfl rfl c.lastError
  by_cases failed : c.status = -1
  · have next : d.rip = (Site.wrapper ⟨68, by decide⟩).pc owner.rip := by
      rw [dState, bPC]
      simp only [failed, beq_self_eq_true, if_true, Site.pc, BitVec.add_assoc]
      rfl
    have selected : pollContinuation c = ⟨68, by decide⟩ := by
      cases c with
      | failed => rfl
      | timedOut => exact False.elim ((by decide : (0#32) ≠ -1) failed)
      | signaled => exact False.elim ((by decide : (1#32) ≠ -1) failed)
    refine ⟨d, _, (replayA.append replayB).append replayD, ?_,
      by simp [failed], dLive, dReg, dMem, dDF⟩
    rwa [selected]
  · have dPC : d.rip = (Site.wrapper ⟨29, by decide⟩).pc owner.rip := by
      rw [dState, bPC]
      simp only [beq_iff_eq, if_neg failed, Site.pc, BitVec.add_assoc]
      rfl
    have eState : e = _ := test_timeout d dLive
    have eLive : e.ms = none := by rw [eState]; exact dLive
    have eMem : e.mem = s.mem := by rw [eState]; exact dMem
    have eReg : e.regs = {s.regs with r13 := 0} := by rw [eState]; exact dReg
    have ePC : e.rip = (Site.wrapper ⟨30, by decide⟩).pc owner.rip := by
      rw [eState, dPC]
      simp only [Site.pc, BitVec.add_assoc]
      rfl
    have timeout : Cc.e.eval e.flags = (c.status == 0) := by
      rw [eState]
      change Cc.e.eval (Flags.logic .d _ _ d.flags) = _
      rw [timeout_taken]
      have low (x : Val) : (Value.trunc .d ((Value.trunc .d x) &&& (Value.trunc .d x))).truncate 32
          = x.truncate 32 := by simp [Value.trunc, Size.mask]; bv_decide
      change ((Value.trunc .d ((Value.trunc .d d.regs.rax) &&& (Value.trunc .d d.regs.rax))).truncate 32
        == 0) = _
      rw [low, dReg, status]
    have timeoutCanon : canonical (e.rip + 6 + 134) = true := by
      rw [ePC]
      simp only [Site.pc, BitVec.add_assoc]
      exact poll_target_canonical entry 255 (by decide)
    have fState : f = {e with rip := if c.status == 0 then e.rip + 6 + 134 else e.rip + 6} := by
      change step jumpTimeout e = _
      rw [jumpTimeout, step_jcc .e 134 eLive (fun _ => timeoutCanon), timeout]
      rfl
    have replayE := poll_branch_step entry (layout d dMem) ⟨29, by decide⟩ dLive dPC testTimeout
      (by decide +kernel) rfl rfl c.lastError
    have replayF := poll_branch_step entry (layout e eMem) ⟨30, by decide⟩ eLive ePC jumpTimeout
      (by decide +kernel) rfl rfl c.lastError
    have next : f.rip = (Site.wrapper (pollContinuation c)).pc owner.rip := by
      rw [fState, ePC]
      cases c with
      | failed => exact False.elim (failed rfl)
      | timedOut => simp only [PollCompletion.status, beq_iff_eq, if_pos (rfl : 0#32 = 0), if_neg (by decide : 1#32 ≠ 0), Site.pc, pollContinuation, BitVec.add_assoc]; rfl
      | signaled => simp only [PollCompletion.status, beq_iff_eq, if_pos (rfl : 0#32 = 0), if_neg (by decide : 1#32 ≠ 0), Site.pc, pollContinuation, BitVec.add_assoc]; rfl
    have fLive : f.ms = none := by rw [fState]; exact eLive
    have fReg : f.regs = {s.regs with r13 := 0} := by rw [fState]; exact eReg
    have fMem : f.mem = s.mem := by rw [fState]; exact eMem
    have fDF : f.flags.df = s.flags.df := by
      rw [fState, eState]
      exact dDF
    exact ⟨f, _, (((replayA.append replayB).append replayD).append replayE).append replayF,
      next, by simp only [List.length_append, List.length_cons, List.length_nil, if_neg failed], fLive, fReg, fMem, fDF⟩

private def testInterval : Instr := ⟨.bin .test .d (.reg .r14) (.reg .r14), 3⟩
private def jumpExpired : Instr := ⟨.jcc .e 27, 2⟩

/-- A zero poll status enters this block. The saved capped interval distinguishes
an already-confirmed zero-duration poll from a wait that needs a second clock read. -/
theorem poll_timeout_dispatch {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (pc : s.rip = (Site.wrapper ⟨61, by decide⟩).pc owner.rip) :
    ∃ (out : Cpu) (trace : List Trace),
      Replay g api owner socket s none trace [] out none ∧ trace.length = 2 ∧
      out.rip = (Site.wrapper (if s.regs.r14.truncate 32 = 0 then ⟨70, by decide⟩ else ⟨63, by decide⟩)).pc
        owner.rip ∧ out.ms = none ∧ out.regs = s.regs ∧ out.mem = s.mem := by
  let test := step testInterval s
  let branch := step jumpExpired test
  have effect : test = {s with
      flags := Flags.logic .d (Value.trunc .d ((s.getReg .d .r14) &&& (s.getReg .d .r14)))
        (s.oracle.bits s.oracle.cursor) s.flags
      oracle := {s.oracle with cursor := s.oracle.cursor + 1}
      rip := s.rip + 3} := by
    simp [test, testInterval, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
      Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Regs.get, Cpu.undefBit, Oracle.draw]
  have testLive : test.ms = none := by rw [effect]; exact live
  have testPC : test.rip = (Site.wrapper ⟨62, by decide⟩).pc owner.rip := by
    rw [effect, pc]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have testFrame : Frame owner test := by rw [effect]; exact stable
  have taken : Cc.e.eval test.flags = (s.regs.r14.truncate 32 == 0) := by
    rw [effect]
    change Cc.e.eval (Flags.logic .d _ _ s.flags) = _
    rw [timeout_taken]
    have low (x : Val) : (Value.trunc .d ((Value.trunc .d x) &&& (Value.trunc .d x))).truncate 32
        = x.truncate 32 := by simp [Value.trunc, Size.mask]; bv_decide
    change ((Value.trunc .d ((Value.trunc .d s.regs.r14) &&& (Value.trunc .d s.regs.r14))).truncate 32
      == 0) = _
    rw [low]
  have target : canonical (test.rip + 2 + 27) = true := by
    rw [testPC]
    simp only [Site.pc, BitVec.add_assoc]
    exact poll_target_canonical entry 287 (by decide)
  have branchEffect : branch = {test with
      rip := if s.regs.r14.truncate 32 == 0 then test.rip + 2 + 27 else test.rip + 2} := by
    change step jumpExpired test = _
    rw [jumpExpired, step_jcc .e 27 testLive (fun _ => target), taken]
    rfl
  have first := poll_branch_step entry stable ⟨61, by decide⟩ live pc testInterval
    (by decide +kernel) rfl rfl none
  have second := poll_branch_step entry testFrame ⟨62, by decide⟩ testLive testPC jumpExpired
    (by decide +kernel) rfl rfl none
  refine ⟨branch, _, first.append second, rfl, ?_, ?_, ?_, ?_⟩
  · rw [branchEffect, testPC]
    by_cases zero : s.regs.r14.truncate 32 = 0 <;>
      simp only [beq_iff_eq, zero, if_true, if_false, Site.pc, BitVec.add_assoc] <;> rfl
  · rw [branchEffect, effect]; exact live
  · rw [branchEffect, effect]
  · rw [branchEffect, effect]

private def moveSample : Instr := ⟨.mov .q (.reg .rcx) (.reg .rax), 3⟩
private def readDeadline : Instr := ⟨.mov .q (.reg .r8) (.mem {base := some .rbp}), 4⟩

private theorem read_deadline_effect (s : Cpu) (live : s.ms = none) :
    step readDeadline s = {s with
      regs := {s.regs with r8 := s.mem.readSize .q s.regs.rbp}
      rip := s.rip + 4} := by
  have full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [readDeadline, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg,
    Cpu.setRip, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, full, Ea.addr, Ea.offset]

set_option maxHeartbeats 200000 in
private theorem initial_inputs {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (pc : s.rip = owner.rip + 0x1f) (src : s.regs.rbp = (deadlineWord owner).base) :
    ∃ (t : Cpu) (trace : List Trace), Replay g api owner socket s none trace [] t none ∧
      trace.length = 2 ∧ t.ms = none ∧ t.rip = (Site.wrapper ⟨13, by decide⟩).pc owner.rip ∧
      t.mem = s.mem ∧ intervalProtected t = intervalProtected s ∧
      t.regs.r8 = deadline.toBitVec ∧ t.regs.rcx = s.regs.rax ∧ t.flags.df = s.flags.df := by
  have full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  let a := step moveSample s
  let t := step readDeadline a
  have aState : a = {s with regs := {s.regs with rcx := s.regs.rax}, rip := s.rip + 3} := by
    simp [a, moveSample, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg,
      Cpu.setRip, Cpu.setReg, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set,
      Value.writeView, Value.trunc, Size.mask, full]
  have aPC : a.rip = (Site.wrapper ⟨12, by decide⟩).pc owner.rip := by
    rw [aState, pc]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have aLive : a.ms = none := by rw [aState]; exact live
  have aFrame : Frame owner a := by rw [aState]; exact stable
  let target := deadlineWord owner
  have aPtr : a.regs.rbp = target.base := by rw [aState]; exact src
  have valid := entry.regionsValid target (by simp [target, stableData])
  have grant : Reads g owner target.base 8 := by
    refine ⟨fun j jf => ⟨target, by simp [target, ownerReads], offset_in valid jf⟩, ?_⟩
    exact fun j jf => entry.reads target (by simp [target, stableData]) _ (offset_in valid jf)
  have memory : a.mem.readSize .q target.base = deadline.toBitVec := by
    rw [← entry.deadline]
    apply read_word_unchanged
    intro j jf
    exact aFrame _ (fun out allowed =>
      entry.immutable target (by simp [target, stableData]) out allowed _ (offset_in valid jf))
  have tState : t = {a with regs := {a.regs with r8 := deadline.toBitVec}, rip := a.rip + 4} := by
    change step readDeadline a = _
    rw [read_deadline_effect a aLive, aPtr, memory]
  have load : AccessLoan g owner a readDeadline := by
    constructor
    · intro p n seen
      have address : (observe a readDeadline).read = some (target.base, 8) := by
        simp [readDeadline, observe, Discv5.ShellReceive.X86_64.Linux.observe, Ea.addr, Ea.offset,
          Regs.get, Size.bytes, aPtr]
      rw [address, Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact grant
    · intro p n seen
      change none = some (p, n) at seen
      cases seen
  have aStep := poll_branch_step entry stable ⟨11, by decide⟩ live pc moveSample
    (by decide +kernel) rfl rfl none
  have body : (⟨owner.rip, Windows.body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
  have second := retire_wrapper (error := none) entry (stable_loaded entry aFrame body entry.wrapper)
    ⟨12, by decide⟩ aLive aPC (by decide +kernel) load
  have tPC : t.rip = (Site.wrapper ⟨13, by decide⟩).pc owner.rip := by
    rw [tState, aPC]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  exact ⟨t, _, aStep.append second, rfl, by rw [tState]; exact aLive, tPC,
    by rw [tState, aState], by rw [tState, aState]; rfl, by rw [tState],
    by rw [tState, aState], by rw [tState, aState]⟩

def firstInterval (deadline : UInt64) (first : Completion) : Nat :=
  WindowsWait.interval deadline (UInt64.ofBitVec (first.value / 10000))

set_option maxHeartbeats 200000 in
theorem reaches_poll_setup {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first : Completion) :
    ∃ (s : Cpu) (trace : List Trace),
      Replay g api owner socket owner none trace [.clock first] s none ∧ trace.length ≤ 31 ∧
      Frame owner s ∧ SavedRegisters owner s ∧ s.ms = none ∧ s.regs.rsp = localBase owner ∧
      s.rip = owner.rip + 61 ∧ s.regs.rbx = (context owner).base ∧ s.regs.rbp = (deadlineWord owner).base ∧
      s.regs.r12 = (event owner).base ∧
      (s.regs.r8.truncate 32).toNat = firstInterval deadline first ∧
      (s.regs.r14.truncate 32).toNat = firstInterval deadline first ∧ s.flags.df = false := by
  obtain ⟨a, _, clock, clockLen, ready, pc, stk, value, src, input, output, frame, saved, direction⟩ :=
    first_clock_ready entry first
  obtain ⟨b, _, load, loadLen, live, atInterval, memory, kept, deadlineWord, now, bDF⟩ :=
    initial_inputs entry frame ready pc input
  have bFrame : Frame owner b := by
    intro p outside
    rw [memory]
    exact frame p outside
  obtain ⟨_, interval, len, running, nextPC, tMem, v, savedV, stable, tDF⟩ :=
    calculate_interval_replay entry bFrame live atInterval
  let t := calculateInterval b
  have tFrame : Frame owner t := by
    intro p outside
    change ((calculateInterval b).mem).read p = _
    rw [tMem]
    exact bFrame p outside
  have tSaved : SavedRegisters owner t := by simpa only [SavedRegisters, tMem, memory, t] using saved
  have preserved := stable.trans kept
  have stackPtr := (congrArg Prod.fst preserved).trans stk
  have contextPtr := (congrArg (fun x => x.2.1) preserved).trans src
  have deadlinePtr := (congrArg (fun x => x.2.2.1) preserved).trans input
  have eventPtr := (congrArg (fun x => x.2.2.2) preserved).trans output
  have nowSample := now.trans value
  have count : (t.regs.r8.truncate 32).toNat = firstInterval deadline first := by
    change ((calculateInterval b).regs.r8.truncate 32).toNat = _
    rw [v, deadlineWord, nowSample]
    exact WindowsWait.pollArgument deadline _
  have savedCount : (t.regs.r14.truncate 32).toNat = firstInterval deadline first := by
    change ((calculateInterval b).regs.r14.truncate 32).toNat = _
    rw [savedV, deadlineWord, nowSample]
    have low (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_decide
    rw [low]
    exact WindowsWait.pollArgument deadline _
  exact ⟨t, _, (clock.append load).append interval, by simp only [List.length_append, clockLen, loadLen]; omega,
    tFrame, tSaved, running, stackPtr, nextPC, contextPtr, deadlinePtr, eventPtr, count, savedCount, tDF.trans (bDF.trans direction)⟩

theorem frame_with_same_mem {owner s t : Cpu}
    (stable : Frame owner s) (mem : t.mem = s.mem) : Frame owner t := by
  intro p outside
  rw [mem]
  exact stable p outside

theorem execute_poll_failure {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first : Completion)
    (e : UInt32) (valid : validError .windows e) (flags : Option (BitVec 16))
    (pollRegisters errorRegisters : Completion) :
    ∃ out trace args,
      Replay g api owner socket owner none trace
        [.clock first, .poll args (.failed e valid flags) pollRegisters, .lastError e errorRegisters] out none ∧
      args.arguments socket (firstInterval deadline first) ∧ trace.length ≤ 58 ∧ Returned owner out ∧
      out.mem.readSize .q (event owner).base = 24 ∧ out.mem.readSize .q ((event owner).base + 8) = 8 ∧
      out.mem.readSize .q ((event owner).base + 16) = e.toBitVec.zeroExtend 64 := by
  let c : PollCompletion := .failed e valid flags
  obtain ⟨s, _, initial, initLen, stable, saved, live, sp, pc, src, _, output, timeout, _, _⟩ :=
    reaches_poll_setup entry first
  obtain ⟨a, _, args, poll, arg, pollLen, aLive, aPC, aSP, aStatus, aFrame, aSaved, aOutput, _, _, _, _⟩ :=
    poll_native_return entry stable live sp src pc (firstInterval deadline first) timeout
      (WindowsWait.interval_fits _ _) pollRegisters c saved
  obtain ⟨b, tb, choose, bPC, chooseLen, bLive, bRegs, bMem, _⟩ := poll_dispatch entry aFrame aLive aPC c aStatus
  change tb.length = 3 at chooseLen
  have bSaved : SavedRegisters owner b := by simpa only [SavedRegisters, bMem] using aSaved
  have bStack : b.regs.rsp = localBase owner := by rw [bRegs]; exact aSP
  have bOutput : b.regs.r12 = (event owner).base := by rw [bRegs]; exact aOutput.trans output
  obtain ⟨out, _, close, closeLen, returned, size, tag, diagnostic⟩ :=
    publish_native_error entry (frame_with_same_mem aFrame bMem) bLive bStack bPC bOutput bSaved e valid errorRegisters
  exact ⟨out, _, args, ((initial.append poll).append choose).append close, arg,
    by simp only [List.length_append, pollLen, chooseLen, closeLen]; omega, returned, size, tag, diagnostic⟩

theorem execute_poll_timeout {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first : Completion)
    (pollRegisters confirmation : Completion) :
    ∃ out trace args,
      Replay g api owner socket owner none trace
        (.clock first :: .poll args .timedOut pollRegisters ::
          if firstInterval deadline first = 0 then [] else [.clock confirmation]) out none ∧
      args.arguments socket (firstInterval deadline first) ∧ trace.length ≤ 74 ∧ Returned owner out ∧
      out.mem.readSize .q (event owner).base = 24 ∧ out.mem.readSize .q ((event owner).base + 8) = 8 ∧
      out.mem.readSize .q ((event owner).base + 16) =
        (if firstInterval deadline first = 0 ∨ deadline.toNat ≤ (confirmation.value / 10000).toNat
          then 0 else 1237) := by
  let ms := firstInterval deadline first
  obtain ⟨s, _, initial, initLen, stable, saved, live, sp, pc, src, deadlinePtr, output, timeout, savedInterval, _⟩ :=
    reaches_poll_setup entry first
  obtain ⟨a, _, args, poll, arg, pollLen, aLive, aPC, aSP, aStatus, aFrame, aSaved, aOutput, aDeadline, aInterval, _, _⟩ :=
    poll_native_return entry stable live sp src pc ms timeout
      (WindowsWait.interval_fits _ _) pollRegisters .timedOut saved
  obtain ⟨b, tb, choose, bPC, chooseLen, bLive, bRegs, bMem, _⟩ :=
    poll_dispatch entry aFrame aLive aPC .timedOut aStatus
  change tb.length = 5 at chooseLen
  have bFrame := frame_with_same_mem aFrame bMem
  obtain ⟨t, _, check, checkLen, tPC, tLive, tRegs, tMem⟩ := poll_timeout_dispatch entry bFrame bLive bPC
  have tFrame := frame_with_same_mem bFrame tMem
  have tSaved : SavedRegisters owner t := by simpa only [SavedRegisters, tMem, bMem] using aSaved
  have tStack : t.regs.rsp = localBase owner := by rw [tRegs, bRegs]; exact aSP
  have tOutput : t.regs.r12 = (event owner).base := by rw [tRegs, bRegs]; exact aOutput.trans output
  have tDeadline : t.regs.rbp = owner.regs.rsi := by rw [tRegs, bRegs]; exact aDeadline.trans deadlinePtr
  have tZero : t.regs.r13 = 0 := by rw [tRegs, bRegs]
  have bInterval : (b.regs.r14.truncate 32).toNat = ms := by rw [bRegs, aInterval, savedInterval]
  have zero : (b.regs.r14.truncate 32 = 0) ↔ ms = 0 := by
    constructor
    · intro eq
      rw [eq] at bInterval
      exact bInterval.symm
    · intro eq
      apply BitVec.eq_of_toNat_eq
      rw [bInterval, eq]
      rfl
  change ∃ out trace args,
    Replay g api owner socket owner none trace
      (.clock first :: .poll args .timedOut pollRegisters :: if ms = 0 then [] else [.clock confirmation]) out none ∧
    args.arguments socket ms ∧ trace.length ≤ 74 ∧ Returned owner out ∧
    out.mem.readSize .q (event owner).base = 24 ∧ out.mem.readSize .q ((event owner).base + 8) = 8 ∧
    out.mem.readSize .q ((event owner).base + 16) =
      (if ms = 0 ∨ deadline.toNat ≤ (confirmation.value / 10000).toNat then 0 else 1237)
  have earlier := ((initial.append poll).append choose).append check
  by_cases immediate : ms = 0
  · rw [if_pos (zero.mpr immediate)] at tPC
    obtain ⟨out, _, close, closeLen, returned, _, size, tag, diagnostic⟩ :=
      publish_idle_and_return entry tFrame tLive tOutput tPC tSaved tStack
    rw [tOutput] at size tag
    rw [tOutput, tZero] at diagnostic
    rw [if_pos immediate, if_pos (Or.inl immediate)]
    exact ⟨out, _, args, earlier.append close, arg,
      by simp only [List.length_append, pollLen, chooseLen, checkLen, closeLen]; omega, returned, size, tag, diagnostic⟩
  · rw [if_neg (fun eq => immediate (zero.mp eq))] at tPC
    obtain ⟨out, _, close, closeLen, returned, size, tag, diagnostic⟩ :=
      confirm_clock_and_return entry tFrame tLive tStack tPC tOutput tDeadline tZero tSaved confirmation
    rw [if_neg immediate]
    exact ⟨out, _, args, earlier.append close, arg,
      by simp only [List.length_append, pollLen, chooseLen, checkLen]; omega,
      returned, size, tag, by simpa only [immediate, false_or] using diagnostic⟩

end Discv5.ShellReceive.X86_64.Windows
