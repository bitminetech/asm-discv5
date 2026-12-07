import Proofs.Discv5RequestMessageARM64UInt
import Proofs.Discv5IPLANARM64Run

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.IPLAN.ARM64 (compared32 cmp32_effect cmp32_eq)

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

def requestPrefixEnd (s : State) : Address := source s + 9#64

def dispatchTrace (s : State) : List Access :=
  [plain s.pc 17, readEvent s.pc 18 (request s + 125#64) 1, plain s.pc 19, plain s.pc 20]

structure Dispatch (s t : State) (i : Site) : Prop where
  cursor : Cursor s i t
  scratchReg : t.readReg64 (.gpr 28) = scratch s
  requestReg : t.readReg64 (.gpr 19) = request s
  ptr : t.readReg64 (.gpr 20) = requestPrefixEnd s
  contents : t.mem = afterStoreMemory s

theorem Cursor.jumpAt {initial s : State} {i j : Site} (entry : Entry initial) (cursor : Cursor initial i s)
    (offset : Address) (code : instructions[i.val]! = .b offset)
    (next : BitVec.ofNat 64 (4 * i.val) + offset = BitVec.ofNat 64 (4 * j.val)) :
    let t := s.setPC (sitePC initial.pc j)
    Replay initial.pc (returnPC initial) s [plain initial.pc i] t ∧ Cursor initial j t := by
  apply cursor.jump entry
  · rw [code]
    change s.setPC (s.pc + offset) = _
    rw [cursor.pc, site_add _ i j offset next]
  · rw [code]
    exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc

private theorem dispatch_branch {s t : State} {j : Site} (entry : Entry s) (cursor : Cursor s 20 t)
    (taken : Bool) (same : Bool.not t.pstate.z = taken)
    (target : BitVec.ofNat 64 80 + (if taken then 32#64 else 4#64) = BitVec.ofNat 64 (4 * j.val)) :
    let next := t.setPC (sitePC s.pc j)
    Replay s.pc (returnPC s) t [plain s.pc 20] next ∧ Cursor s j next := by
  apply cursor.jump entry
  · change (if !t.pstate.z then t.setPC (t.pc + 32#64) else t.advancePC) = _
    rw [same]
    cases taken with
    | false =>
      change t.setPC (t.pc + 4#64) = _
      rw [cursor.pc, site_add _ 20 j 4#64 (by exact target)]
    | true =>
      change t.setPC (t.pc + 32#64) = _
      rw [cursor.pc, site_add _ 20 j 32#64 (by exact target)]
  · exact congrArg (fun pc => (⟨pc, none, none⟩ : Access)) cursor.pc

theorem dispatch {s t : State} (entry : Entry s) (before : StoreDone s t) :
    ∃ u, Replay s.pc (returnPC s) t (dispatchTrace s) u ∧
      (if requestType s = 1#8 then Dispatch s u 21 else Dispatch s u 28) := by
  obtain ⟨h17, c18⟩ := before.cursor.addAt (j := 18) entry 20 20 8 (by decide) (by decide) rfl rfl
  let u18 := writeAt t 20 (t.readReg64 (.gpr 20) + 8#64) (sitePC s.pc 18)
  have c18' : Cursor s 18 u18 := c18
  have base : u18.readReg64 (.gpr 19) = request s := (write_other _ _ _ _ _ (by decide)).trans before.requestReg
  obtain ⟨h18, c19⟩ := c18'.loadByte (j := 19) entry 9 19 (requestLoan s) 125
    (by simp [readRegions]) (show 126 ≤ 146 from by decide) base (by decide) (by decide) rfl rfl
  let u19 := writeAt u18 9 ((requestType s).zeroExtend 64) (sitePC s.pc 19)
  have c19' : Cursor s 19 u19 := c19
  let u20 := compared32 u19 (.gpr 9) 1
  have at20 : u20.pc = sitePC s.pc 20 := by
    change sitePC s.pc 19 + 4#64 = _
    exact site_add _ 19 20 4#64 rfl
  have h19 : Replay s.pc (returnPC s) u19 [plain s.pc 19] u20 :=
    c19'.instruction entry (cmp32_effect s.pc u19 (.gpr 9) 1) (congrArg (fun pc => (⟨pc, none, none⟩ : Access)) c19'.pc)
  have c20 : Cursor s 20 u20 := ⟨at20, c19'.live, c19'.mem, c19'.sp,
    c19'.frame.trans (core_flags _ _ _)⟩
  have reg32 : u19.readReg32 (.gpr 9) = (requestType s).zeroExtend 32 := by
    have w := write_same u18 9 ((requestType s).zeroExtend 64) (sitePC s.pc 19) (by decide)
    change ((writeAt u18 9 ((requestType s).zeroExtend 64) (sitePC s.pc 19)).readReg64 (.gpr 9)).truncate 32 = _
    rw [w]
    simp
  have bit : u20.pstate.z = (requestType s == 1#8) := by
    change (AddWithCarry32 (u19.readReg32 (.gpr 9)) (~~~1#32) true).2.z = _
    rw [cmp32_eq, reg32]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have low := congrArg (BitVec.truncate 8) h
      simpa using low
    · intro h
      rw [h]
      rfl
  have pos : u20.readReg64 (.gpr 20) = requestPrefixEnd s := by
    change u19.readReg64 (.gpr 20) = _
    rw [show u19.readReg64 (.gpr 20) = u18.readReg64 (.gpr 20) from write_other _ _ _ _ _ (by decide),
      show u18.readReg64 (.gpr 20) = t.readReg64 (.gpr 20) + 8#64 from write_same _ _ _ _ (by decide),
      show t.readReg64 (.gpr 20) = source s + 1#64 from before.ptr, requestPrefixEnd, BitVec.add_assoc]
    rfl
  have preserve (r : BitVec 5) (hne9 : r ≠ 9#5) (hne20 : r ≠ 20#5) :
      u20.readReg64 (.gpr r) = t.readReg64 (.gpr r) := by
    change u19.readReg64 (.gpr r) = _
    exact (write_other _ _ _ _ _ hne9).trans (write_other _ _ _ _ _ hne20)
  by_cases ping : requestType s = 1#8
  · have z : Bool.not u20.pstate.z = false := by rw [bit, ping]; rfl
    obtain ⟨branch, next⟩ := dispatch_branch (j := 21) entry c20 false z rfl
    refine ⟨_, h17.append (h18.append (h19.append branch)), ?_⟩
    rw [if_pos ping]
    exact ⟨next, (preserve 28 (by decide) (by decide)).trans before.scratchReg,
      (preserve 19 (by decide) (by decide)).trans before.requestReg, pos, before.contents⟩
  · have z : Bool.not u20.pstate.z = true := by simp [bit, ping]
    obtain ⟨branch, next⟩ := dispatch_branch (j := 28) entry c20 true z rfl
    refine ⟨_, h17.append (h18.append (h19.append branch)), ?_⟩
    rw [if_neg ping]
    exact ⟨next, (preserve 28 (by decide) (by decide)).trans before.scratchReg,
      (preserve 19 (by decide) (by decide)).trans before.requestReg, pos, before.contents⟩

def pingTrace (s : State) (uintTrace : List RLPUInt.ARM64.Access) : List Access :=
  [plain s.pc 21, readEvent s.pc 22 (scratch s + 8#64) 8, readEvent s.pc 23 (context s + 104#64) 8,
    plain s.pc 24] ++ uintTrace.map adaptUInt ++ [plain s.pc 25, plain s.pc 26, plain s.pc 27]

def pingCanonical (s : State) : List RLPUInt.ARM64.Access :=
  scalarTrace (uintTarget s.pc) (requestPrefixEnd s) (sequence s)

def payloadMemory (s : State) : Memory :=
  (spilled s).writeBytes (source s) (payload (requestIdValue s) (requestType s) (sequence s) (distances s))

structure FinishArgs (s t : State) : Prop where
  cursor : Cursor s 47 t
  scratchReg : t.readReg64 (.gpr 28) = scratch s
  tag : t.readReg64 .x1 = messageType (requestType s)
  last : t.readReg64 .x2 =
    source s + BitVec.ofNat 64 (payload (requestIdValue s) (requestType s) (sequence s) (distances s)).length
  contents : t.mem = payloadMemory s

theorem ping_path {s a : State} (callee : CheckedUInt) (entry : Entry s) (guard : requestType s = 1#8)
    (before : Dispatch s a 21) : ∃ t,
    Replay s.pc (returnPC s) a (pingTrace s (pingCanonical s)) t ∧ FinishArgs s t ∧
      (pingCanonical s).length ≤ 45 ∧ TraceGranted s (pingTrace s (pingCanonical s)) := by
  obtain ⟨h21, c22⟩ := before.cursor.moveAt (j := 22) entry 0 20 (by decide) (by decide) rfl rfl
  let t22 := writeAt a 0 (a.readReg64 (.gpr 20)) (sitePC s.pc 22)
  have c22' : Cursor s 22 t22 := c22
  let scratchLoan : Region := stateLoan s
  have scratchReg : t22.readReg64 (.gpr 28) + 8#64 = scratchLoan.base := by
    rw [show t22.readReg64 (.gpr 28) = a.readReg64 (.gpr 28) from write_other _ _ _ _ _ (by decide), before.scratchReg]
    rfl
  -- LDR uses the scratch register as its addressing base. The projected
  -- grant authenticates the exact eight-byte state pointer field.
  have stateRead : t22.mem.canRead (t22.readReg64 (.gpr 28) + 8#64) 8 = true := by
    rw [scratchReg]
    exact c22'.mem.read _ _ entry.stateRead
  have stateVal : t22.mem.read64 (t22.readReg64 (.gpr 28) + 8#64) = context s := by
    rw [scratchReg]
    apply word_agrees
    intro i hi
    have stable := loan_byte entry c22'.mem scratchLoan (by simp [scratchLoan, readRegions]) 0 8
      (show 8 ≤ 8 from Nat.le_refl _) i hi
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using stable
  have h22 := c22'.write (j := 23) entry 9 (context s) (by decide)
    (by
      change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) (8#64))) t22 = _
      rw [Discv5.Model.NodeCount.ARM64.eval_load64 t22 9 28 8#64 (by decide) stateRead,
        stateVal, c22'.pc, site_add _ 22 23 _ rfl])
    (by
      change (⟨t22.pc, some (t22.readReg64 (.gpr 28) + 8#64, 8), none⟩ : Access) = _
      rw [scratchReg, c22'.pc])
  obtain ⟨h22, c23⟩ := h22
  let t23 := writeAt t22 9 (context s) (sitePC s.pc 23)
  have c23' : Cursor s 23 t23 := c23
  have address : t23.readReg64 (.gpr 9) + 104#64 = (sequenceLoan s).base := by
    change (writeAt t22 9 (context s) (sitePC s.pc 23)).readReg64 (.gpr 9) + 104#64 = _
    rw [write_same _ _ _ _ (by decide)]
    rfl
  have read : t23.mem.canRead (t23.readReg64 (.gpr 9) + 104#64) 8 = true := by
    rw [address]
    exact c23'.mem.read _ _ entry.sequenceRead
  have data : t23.mem.read64 (t23.readReg64 (.gpr 9) + 104#64) = sequence s := by
    rw [address]
    apply word_agrees
    intro i hi
    have stable := loan_byte entry c23'.mem (sequenceLoan s) (by simp [readRegions]) 0 8
      (show 8 ≤ 8 from Nat.le_refl _) i hi
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using stable
  obtain ⟨h23, c24⟩ := c23'.write (j := 24) entry 1 (sequence s) (by decide)
    (by
      change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 9) (104#64))) t23 = _
      rw [Discv5.Model.NodeCount.ARM64.eval_load64 t23 1 9 104#64 (by decide) read, data, c23'.pc, site_add _ 23 24 _ rfl])
    (by
      change (⟨t23.pc, some (t23.readReg64 (.gpr 9) + 104#64, 8), none⟩ : Access) =
        readEvent s.pc 23 (context s + 104#64) 8
      rw [address, c23'.pc]
      rfl)
  have place := uint_bound (sequence s)
  have cursorDst : (writeAt t23 1 (sequence s) (sitePC s.pc 24)).readReg64 .x0 = source s + 9#64 := by
    change (writeAt t23 1 (sequence s) (sitePC s.pc 24)).readReg64 (.gpr 0) = _
    rw [write_other _ _ _ _ _ (by decide), show t23.readReg64 (.gpr 0) = t22.readReg64 (.gpr 0) from
      write_other _ _ _ _ _ (by decide), show t22.readReg64 (.gpr 0) = a.readReg64 (.gpr 20) from write_same _ _ _ _ (by decide)]
    exact before.ptr
  obtain ⟨b, trace, accepted, complete, call, c25, memory, pointer, registers, bound, uintSafe⟩ :=
    call_uint (j := 25) callee entry c24 (-10368#64) rfl rfl (ping_call_target s.pc)
      9 (sequence s) (by omega) cursorDst (write_same _ _ _ _ (by decide))
  obtain ⟨h25, c26⟩ := c25.moveAt (j := 26) entry 2 0 (by decide) (by decide) rfl rfl
  obtain ⟨h26, c27⟩ := c26.constantAt (j := 27) entry 1 1 (by decide) (by decide) rfl rfl
  obtain ⟨h27, c47⟩ := c27.jumpAt (j := 47) entry 80 rfl rfl
  have payloadEq : payload (requestIdValue s) (requestType s) (sequence s) (distances s) =
      (136#8 :: idBytes s) ++ uintBytes (sequence s) := by
    unfold payload idBytes StoreBE.ethlibEncode uintBytes
    rw [if_pos (show requestType s = (1 : BitVec 8) from guard)]
  have lengthEq : (payload (requestIdValue s) (requestType s) (sequence s) (distances s)).length =
      9 + (uintBytes (sequence s)).length := by rw [payloadEq]; simp [idBytes]; omega
  have tag : messageType (requestType s) = 1#64 := by
    unfold messageType
    rw [if_pos (show requestType s = (1 : BitVec 8) from guard)]
    rfl
  have memoryEq : b.mem = payloadMemory s := by
    change b.mem = _
    rw [memory, show (writeAt t23 1 (sequence s) (sitePC s.pc 24)).mem = a.mem from rfl, before.contents]
    unfold payloadMemory afterStoreMemory initialPrefix
    rw [payloadEq, Discv5.Copy.ARM64.writeBytes_append]
    have prefixLen : (136#8 :: idBytes s).length = 9 := by simp [idBytes]
    rw [prefixLen]
    have dataEq : (spilled s).writeBytes (source s) (136#8 :: idBytes s) =
        ((spilled s).write8 (source s) 136).writeBytes (source s + 1#64) (idBytes s) := by
      rw [Memory.writeBytes]
      rfl
    rw [dataEq]
  have scratchB : b.readReg64 (.gpr 28) = scratch s := by
    have inherited := registers 28 (by decide) (by decide)
    change b.readReg64 (.gpr 28) = _
    exact inherited.trans ((write_other _ 1 28 _ _ (by decide)).trans
      ((write_other _ 9 28 _ _ (by decide)).trans ((write_other _ 0 28 _ _ (by decide)).trans before.scratchReg)))
  have canonical : trace = pingCanonical s := by
    refine (uint_call_trace callee accepted complete).trans (scalar_trace_eq _ _ _ _ rfl cursorDst ?_)
    exact write_same t23 1 (sequence s) (sitePC s.pc 24) (by decide)
  rw [canonical] at call bound uintSafe
  refine ⟨_, ?_, ⟨c47, ?_, ?_, ?_, memoryEq⟩, bound, ?_⟩
  · have path := (h21.append (h22.append h23)).append (call.append (h25.append (h26.append h27)))
    simpa only [pingTrace, List.append_assoc, List.cons_append, List.nil_append] using path
  · exact (write_other _ 1 28 _ _ (by decide)).trans ((write_other _ 2 28 _ _ (by decide)).trans scratchB)
  · rw [tag]
    exact write_same _ 1 _ _ (by decide)
  · rw [lengthEq]
    exact (write_other _ 1 2 _ _ (by decide)).trans ((write_same _ 2 _ _ (by decide)).trans pointer)
  · have stateSafe : Granted s (readEvent s.pc 22 (scratch s + 8#64) 8) := by
      simpa only [stateLoan, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        grant_input entry 22 (stateLoan s) 0 8 (by simp [readRegions]) (show 0 + 8 ≤ 8 by decide)
    have seqSafe : Granted s (readEvent s.pc 23 (context s + 104#64) 8) := by
      simpa only [sequenceLoan, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
        grant_input entry 23 (sequenceLoan s) 0 8 (by simp [readRegions]) (show 0 + 8 ≤ 8 by decide)
    have before := grants_cons (grant_plain entry 21) (grants_cons stateSafe (grants_cons seqSafe (grants_nil _)))
    have after := grants_cons (grant_plain entry 25) (grants_cons (grant_plain entry 26)
      (grants_cons (grant_plain entry 27) (grants_nil _)))
    simpa only [pingTrace, List.append_assoc, List.cons_append, List.nil_append] using
      grants_append before (grants_append uintSafe after)

end Discv5.RequestMessage.ARM64
