import Proofs.Discv5ShellReceiveARM64WindowsReceive
import Equal.Discv5ShellEndpointARM64Windows

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.ShellSockaddr.ARM64 (Within observe)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem valid_slice {reg : Region} (valid : reg.Valid) {off width : Nat}
    (fits : off + width ≤ reg.size) : (Region.mk (reg.base + BitVec.ofNat 64 off) width).Valid := by
  change (reg.base + BitVec.ofNat 64 off).toNat + width ≤ 2^64
  have h : reg.base.toNat + reg.size ≤ 2^64 := valid
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have small : off % 2^64 ≤ off := Nat.mod_le _ _
  have sum : (reg.base.toNat + off % 2^64) % 2^64 ≤ reg.base.toNat + off % 2^64 := Nat.mod_le _ _
  omega

theorem endpoint_entry {api table socket deadline owner child}
    (entry : Entry api table socket deadline owner) (stable : Frame owner child)
    (live : child.status = .Running) (pc : child.pc = endpointPC owner.pc)
    (sp : child.sp = localBase owner) (link : resume child = pcAt owner.pc ⟨43, by decide⟩)
    (source : child.readReg64 .x0 = localBase owner)
    (target : child.readReg64 .x1 = (event owner).base + 16) :
    Discv5.ShellEndpoint.ARM64.Entry .windows child ∧
      Reads owner child (child.readReg64 .x0) 24 ∧ Writes owner child (child.readReg64 .x1) 32 := by
  let code : Region := ⟨endpointPC owner.pc, 136⟩
  have size : (Discv5.ShellEndpoint.ARM64.image .windows).length = 136 := by decide +kernel
  have inCode : code ∈ linkedCode owner := by simp [code, linkedCode, size]
  have codeValid := entry.regionsValid code (by simp [inCode])
  have stackValid := entry.regionsValid (stack owner) (by simp [ownerWrites])
  have eventValid := entry.regionsValid (event owner) (by simp [ownerWrites])
  have loaded : Discv5.ShellEndpoint.ARM64.ImageLoaded .windows child.pc child.mem := by
    rw [pc]
    intro i
    obtain ⟨aligned, exec, word⟩ := entry.endpointLoaded i
    have same (j : Nat) (jf : j < 4) :
        child.mem.cells (Discv5.ShellEndpoint.ARM64.sitePC (endpointPC owner.pc) i + BitVec.ofNat 64 j) =
          owner.mem.cells (Discv5.ShellEndpoint.ARM64.sitePC (endpointPC owner.pc) i + BitVec.ofNat 64 j) := by
      apply stable.1
      intro out writes
      apply entry.immutable code (by simp [inCode]) out writes
      rw [Discv5.ShellEndpoint.ARM64.sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact offset_in codeValid (by change 4 * i.val + j < 136; have := i.isLt; omega)
    exact ⟨aligned, (Discv5.ENREndpoint.ARM64.allPerm_same _ _ _ same).trans exec,
      (Discv5.ENREndpoint.ARM64.read32_same _ same).trans word⟩
  have read : Reads owner child (child.readReg64 .x0) 24 := by
    rw [source]
    have h := local_reads entry stable 0 24 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have write : Writes owner child (child.readReg64 .x1) 32 := by
    rw [target]
    exact event_writes entry stable 16 32 (by decide)
  have inputOwn (a : Address) (inside : Within (child.readReg64 .x0) 24 a) : (stack owner).Contains a := by
    obtain ⟨j, jf, rfl⟩ := inside
    have start : localBase owner = (stack owner).base + BitVec.ofNat 64 80 := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using local_offset owner 0
    rw [source, start, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in stackValid (by change 80 + 0 + j < 304; omega)
  have outputOwn (a : Address) (inside : Within (child.readReg64 .x1) 32 a) : (event owner).Contains a := by
    obtain ⟨j, jf, rfl⟩ := inside
    rw [target]
    exact event_contains entry 16 32 (by decide) jf
  have callerLoad := (loaded_wrapper entry stable) ⟨43, by decide⟩
  have retAligned : (resume child).toNat % 4 = 0 := by rw [link]; exact callerLoad.1
  have retExec : child.mem.canExec (resume child) 4 = true := by rw [link]; exact callerLoad.2.1
  refine ⟨⟨loaded, live, ?_, ?_, ?_, read.2, write.2, ?_, ?_, ?_, retAligned, retExec, ?_⟩, read, write⟩
  · rw [pc]
    exact codeValid
  · change Region.Valid ⟨child.readReg64 .x0, 24⟩
    rw [source, ← BitVec.add_zero (localBase owner), show 0#64 = BitVec.ofNat 64 0 from rfl, local_offset]
    exact valid_slice stackValid (off := 80) (width := 24) (by change 80+24 ≤ 304; decide)
  · change Region.Valid ⟨child.readReg64 .x1, 32⟩
    rw [target]
    exact valid_slice eventValid (off := 16) (width := 32) (by change 16+32 ≤ eventCapacity; decide)
  · intro a left right
    exact entry.separate a (inputOwn a left) (outputOwn a right)
  · intro a left right
    obtain ⟨j, jf, rfl⟩ := left
    have belongs : code.Contains (child.pc + BitVec.ofNat 64 j) := by
      rw [pc]
      exact offset_in codeValid jf
    exact entry.immutable code (by simp [inCode]) (event owner) (by simp [ownerWrites]) _
      belongs (outputOwn _ right)
  · rintro ⟨i, small, hit⟩
    change resume child = child.pc + BitVec.ofNat 64 i at hit
    rw [link, pc, pcAt, endpointPC, BitVec.sub_eq_add_neg, BitVec.add_assoc] at hit
    have localEq := (BitVec.add_right_inj owner.pc).mp hit
    have natEq := congrArg BitVec.toNat localEq
    change 172 = (18446744073709550656 + i % 2 ^ 64) % 2 ^ 64 at natEq
    rw [Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : 18446744073709550656 + i < 2^64)] at natEq
    omega
  · rw [sp, localBase, BitVec.toNat_sub_of_le (by change 224 ≤ owner.sp.toNat; have := entry.stackRoom; omega)]
    have := entry.stackAlignment
    have := entry.stackRoom
    change (owner.sp.toNat - 224) % 16 = 0
    omega

def endpointChild (owner s : State) : State :=
  let a := (s.writeReg64 .x0 s.sp).advancePC
  let b := (a.writeReg64 .x1 (s.readReg64 (.gpr 21) + 16)).advancePC
  (b.writeReg64 .lr (pcAt owner.pc ⟨43, by decide⟩)).setPC (endpointPC owner.pc)

private theorem endpoint_readable (s : State) (a : Address) (n : Nat) (read : s.mem.canRead a n = true) :
    (Discv5.ShellEndpoint.ARM64.nativeState .windows s).mem.canRead a n = true := by
  open Discv5.ShellEndpoint.ARM64 in
  open Discv5.ShellReceive.ARM64.Linux (word_readable bytes_readable) in
  unfold nativeState
  by_cases v4 : is4 .windows s
  · rw [if_pos v4]
    change ((mem4 (portStored s).mem (output s) _).canRead a n) = true
    unfold mem4
    apply word_readable
    rw [Discv5.ENREndpoint.ARM64.write32_bytes]
    apply bytes_readable
    exact word_readable _ _ _ _ _ (word_readable _ _ _ _ _
      (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ read))))
  · rw [if_neg v4]
    by_cases v6 : is6 .windows s
    · rw [if_pos v6]
      split
      · change ((mem4 (portStored s).mem (output s) _).canRead a n) = true
        unfold mem4
        apply word_readable
        rw [Discv5.ENREndpoint.ARM64.write32_bytes]
        apply bytes_readable
        exact word_readable _ _ _ _ _ (word_readable _ _ _ _ _
          (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ read))))
      · have same : (ready6 .windows s).mem = (portStored s).mem := by
          unfold ready6
          split <;> rfl
        change ((mem6 (ready6 .windows s).mem (output s) _ _).canRead a n) = true
        rw [same]
        unfold mem6
        repeat apply word_readable
        exact read
    · rw [if_neg v6]
      change (portStored s).mem.canRead a n = true
      exact word_readable _ _ _ _ _ (word_readable _ _ _ _ _
        (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ read))))

theorem endpoint_call {api table socket deadline owner s}
    (entry : Entry api table socket deadline owner) (stable : Frame owner s)
    (live : s.status = .Running) (sp : s.sp = localBase owner) (saved : SavedRegisters owner s)
    (pc : s.pc = pcAt owner.pc ⟨40, by decide⟩) (eventPtr : s.readReg64 (.gpr 21) = (event owner).base) :
    let start := endpointChild owner s
    let out := Discv5.ShellEndpoint.ARM64.nativeState .windows start
    ∃ trace, Replay api owner socket s none trace [] out none ∧ trace.length ≤ 29 ∧
      Frame owner out ∧ SavedRegisters owner out ∧ out.status = .Running ∧ out.sp = localBase owner ∧
      out.pc = pcAt owner.pc ⟨43, by decide⟩ ∧ out.readReg64 (.gpr 21) = (event owner).base ∧
      out.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      Discv5.ShellEndpoint.ARM64.Result .windows start out ∧
      (∀ a, ¬Within ((event owner).base + 16) 32 a → out.mem.cells a = s.mem.cells a) := by
  let a := (s.writeReg64 .x0 s.sp).advancePC
  let b := (a.writeReg64 .x1 (s.readReg64 (.gpr 21) + 16)).advancePC
  let start := endpointChild owner s
  let out := Discv5.ShellEndpoint.ARM64.nativeState .windows start
  have aPC : a.pc = pcAt owner.pc ⟨41, by decide⟩ := by
    change s.pc + 4#64 = _
    rw [pc]
    simp [pcAt, BitVec.add_assoc]
  have bPC : b.pc = pcAt owner.pc ⟨42, by decide⟩ := by
    change a.pc + 4#64 = _
    rw [aPC]
    simp [pcAt, BitVec.add_assoc]
  let setInput := Instr.addSubImm .W64 .ADD .x0 .sp 0 false
  let setOutput := Instr.addSubImm .W64 .ADD .x1 (.gpr 21) 16 false
  let callInstr := Instr.bl (-1128)
  have ea : (program owner.pc).evalInst setInput s = a := by
    change (Discv5.Bucket.ARM64.program owner.pc).evalInst
      (.addSubImm .W64 .ADD .x0 .sp 0 false) s = _
    rw [Discv5.Bucket.ARM64.add_imm]
    change (s.writeReg64 .x0 (s.sp + 0#64)).advancePC = a
    rw [BitVec.add_zero]
  have eb : (program owner.pc).evalInst setOutput a = b := by
    exact Discv5.Bucket.ARM64.add_imm owner.pc a .x1 (.gpr 21) 16
  have ec : (program owner.pc).evalInst callInstr b = start := by
    change ((b.writeReg64 .lr (b.pc + 4#64)).setPC (b.pc + (-1128#64))) = _
    have link : b.pc + 4#64 = pcAt owner.pc ⟨43, by decide⟩ := by
      rw [bPC]
      simp [pcAt, BitVec.add_assoc]
    have dest : b.pc + (-1128#64) = endpointPC owner.pc := by
      rw [bPC]
      change owner.pc + 168#64 + (-1128#64) = owner.pc - 960#64
      simp only [BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    rw [link, dest]
    rfl
  have ra := branch_step entry stable ⟨40, by decide⟩ live pc setInput
    (by decide +kernel) none rfl rfl ea
  have rb := branch_step (s := a) entry stable ⟨41, by decide⟩ live aPC setOutput
    (by decide +kernel) none rfl rfl eb
  have rc := branch_step (s := b) entry stable ⟨42, by decide⟩ live bPC callInstr
    (by decide +kernel) none rfl rfl ec
  have startSource : start.readReg64 .x0 = localBase owner := sp
  have startTarget : start.readReg64 .x1 = (event owner).base + 16 := by
    change s.readReg64 (.gpr 21) + 16 = _
    rw [eventPtr]
  obtain ⟨checked, read, write⟩ := endpoint_entry (child := start) entry stable live rfl sp rfl startSource startTarget
  obtain ⟨run, frame⟩ := Discv5.ShellEndpoint.ARM64.run checked
  have abi := Discv5.ShellEndpoint.ARM64.native_abi checked
  have result := Discv5.ShellEndpoint.ARM64.state_result .windows start
  have outside (a : Address) (away : ¬Within ((event owner).base + 16) 32 a) :
      out.mem.cells a = s.mem.cells a := by
    apply frame.1
    simpa only [Discv5.ShellEndpoint.ARM64.output, startTarget] using away
  have outside_event (a : Address) (away : ¬(event owner).Contains a) :
      out.mem.cells a = s.mem.cells a := by
    apply outside
    rintro ⟨i, fit, rfl⟩
    exact away (event_contains entry 16 32 (by decide) fit)
  have stableOut : Frame owner out := by
    refine ⟨?_, ?_, ?_⟩
    · intro a away
      exact (outside_event a (away _ (by simp [ownerWrites]))).trans (stable.1 a away)
    · intro a
      exact (frame.2 a).trans (stable.2.1 a)
    · intro a n permitted
      exact endpoint_readable start a n (stable.2.2 a n permitted)
  have savedOut : SavedRegisters owner out := by
    have keep (off : Nat) (fit : off + 8 ≤ 64) :
        out.mem.read64 (savedBase owner + BitVec.ofNat 64 off) =
          s.mem.read64 (savedBase owner + BitVec.ofNat 64 off) := by
      apply Discv5.ENREndpoint.ARM64.read64_same
      intro j jf
      apply outside_event
      intro eventOwned
      apply entry.separate _ _ eventOwned
      have base : savedBase owner = (stack owner).base + BitVec.ofNat 64 240 := by
        simp only [savedBase, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      rw [base, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact offset_in (entry.regionsValid (stack owner) (by simp [ownerWrites])) (by change _ < 304; omega)
    obtain ⟨h0, h8, h16, h24, h32, h40, h48, h56⟩ := saved
    have first : out.mem.read64 (savedBase owner) = s.mem.read64 (savedBase owner) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using keep 0 (by decide)
    exact ⟨first.trans h0, (keep 8 (by decide)).trans h8, (keep 16 (by decide)).trans h16,
      (keep 24 (by decide)).trans h24, (keep 32 (by decide)).trans h32, (keep 40 (by decide)).trans h40,
      (keep 48 (by decide)).trans h48, (keep 56 (by decide)).trans h56⟩
  have re : Replay api owner socket start none
      ((Discv5.ShellEndpoint.ARM64.nativeTrace .windows start).map Trace.endpoint) [] out none := by
    have h := Replay.endpoint (owner := owner) (api := api) (socket := socket) rfl rfl checked read write run (.done out none)
    simpa only [List.append_nil] using h
  have output : out.readReg64 (.gpr 21) = (event owner).base :=
    (abi.2.2.2 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans eventPtr
  have count : out.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) :=
    abi.2.2.2 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨_, ((ra.append rb).append rc).append re, ?_, stableOut, savedOut,
    abi.1, abi.2.2.1.trans sp, abi.2.1, output, count, result, outside⟩
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  have := Discv5.ShellEndpoint.ARM64.trace_bound .windows start
  omega

end Discv5.ShellReceive.ARM64.Windows
