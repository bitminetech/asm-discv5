import Proofs.Discv5RequestMessageX86_64Payload

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spills spillAddress)

set_option maxRecDepth 14000

structure FinishReady (s t : Cpu) : Prop where
  cursor : Cursor s 44 t
  sp : t.regs.rsp = spillAddress s 7
  scratchReg : t.regs.rdi = scratch s
  tag : t.regs.rsi = messageType (requestType s)
  last : t.regs.rdx = source s + BitVec.ofNat 64 (payloadBytes s).length
  payload : SameTemp s t.mem (StoreBE.X86_64.writeBytes (spills s 6) (source s) (payloadBytes s))

def pingTrace (s : Cpu) (scalar : List RLPUInt.X86_64.Access) : List Access :=
  [event s.rip 18, readEvent s.rip 19 (scratch s + 8#64) 8, readEvent s.rip 20 (context s + 104#64) 8,
    callEvent s 21] ++ scalar.map adaptUInt ++ [event s.rip 22, event s.rip 23, event s.rip 24, event s.rip 43]

def pingCanonical (s : Cpu) : List RLPUInt.X86_64.Access :=
  scalarTrace (uintTarget s.rip) (spillAddress s 8) (prefixEnd s) (sequence s)

theorem ping_path {auth : Authority} {s u : Cpu} (callee : CheckedUInt) (entry : Entry auth s)
    (ping : requestType s = 1#8) (ready : Dispatch s u 18) :
    ∃ t, Replay s.rip (continuation s) u (pingTrace s (pingCanonical s)) t ∧ FinishReady s t ∧
      (pingCanonical s).length ≤ 69 ∧ TraceGranted auth s (pingTrace s (pingCanonical s)) := by
  obtain ⟨move, c19⟩ := ready.cursor.moveAt (j := 19) entry .rdi .rbp 3 rfl rfl
  let t19 := movePC u .rdi u.regs.rbp (sitePC s.rip 19)
  have c19' : Cursor s 19 t19 := c19
  have ctx : t19.mem.readSize .q (t19.regs.r15 + 8#64) = context s := by
    have ptr : t19.regs.r15 = scratch s := ready.scratchReg
    rw [ptr]
    have same := read_stable entry c19'.frame.outside (stateLoan s) (by simp [readRegions]) 0
      (show 0 + 8 ≤ 8 by decide)
    simpa only [stateLoan, BitVec.add_zero] using same
  obtain ⟨contextRead, c20⟩ := c19'.loadAt (j := 20) entry .rax .r15 8 4 rfl rfl
  let t20 := movePC t19 .rax (t19.mem.readSize .q (t19.regs.r15 + 8#64)) (sitePC s.rip 20)
  have c20' : Cursor s 20 t20 := c20
  have ctxReg : t20.regs.rax = context s := ctx
  have seq : t20.mem.readSize .q (t20.regs.rax + 104#64) = sequence s := by
    rw [ctxReg]
    have same := read_stable entry c20'.frame.outside (sequenceLoan s) (by simp [readRegions]) 0
      (show 0 + 8 ≤ 8 by decide)
    simpa only [sequenceLoan, BitVec.add_zero] using same
  obtain ⟨sequenceRead, c21⟩ := c20'.loadAt (j := 21) entry .rsi .rax 104 4 rfl rfl
  let t21 := movePC t20 .rsi (t20.mem.readSize .q (t20.regs.rax + 104#64)) (sitePC s.rip 21)
  have c21' : Cursor s 21 t21 := c21
  have inputSp : t21.regs.rsp = spillAddress s 7 := ready.sp
  have inputDst : t21.regs.rdi = source s + BitVec.ofNat 64 9 := ready.tempReg
  have inputValue : t21.regs.rsi = sequence s := seq
  have size := uint_bound (sequence s)
  obtain ⟨after, trace, encode, c22, sp, memory, endpoint, regs, bound, exactTrace, safe⟩ :=
    call_uint callee entry c21' inputSp (-10075#64) rfl (ping_call_target s.rip) (site_add _ 21 22 5#64 rfl)
      9 (sequence s) (by omega) inputDst inputValue
  obtain ⟨endArg, c23⟩ := c22.moveAt (j := 23) entry .rdx .rax 3 rfl rfl
  obtain ⟨kindArg, c24⟩ := c23.moveImmAt (j := 24) entry .rsi 1 rfl rfl
  obtain ⟨jump, c43⟩ := c24.jumpAt (j := 43) entry 69 rfl rfl
  obtain ⟨stateArg, c44⟩ := c43.moveAt (j := 44) entry .rdi .r15 3 rfl rfl
  have same : SameTemp s after.mem (StoreBE.X86_64.writeBytes (spills s 6) (source s) (payloadBytes s)) := by
    have before : SameTemp s t21.mem (StoreBE.X86_64.writeBytes (spills s 6) (source s) (prefixBytes s)) :=
      id_prefix (t := u) entry ready
    have keepTmp := (temp_call_eq entry t21.mem (sitePC s.rip 22)).trans before
    have joined := keepTmp.written (source s + BitVec.ofNat 64 9) (uintBytes (sequence s))
    rw [← prefix_size s, ← writeBytes_append] at joined
    have payloadEq : payloadBytes s = prefixBytes s ++ uintBytes (sequence s) := by
      unfold payloadBytes payload prefixBytes idBytes StoreBE.ethlibEncode
      rw [if_pos (show requestType s = (1 : BitVec 8) from ping)]
    rw [memory, payloadEq]
    exact joined
  have scratchKept : after.regs.r15 = scratch s := by
    have keep := congrArg Regs.r15 regs
    exact keep.trans ready.scratchReg
  have lengthEq : (payloadBytes s).length = 9 + (uintBytes (sequence s)).length := by
    unfold payloadBytes payload
    rw [if_pos (show requestType s = (1 : BitVec 8) from ping)]
    simp only [List.length_append, List.length_cons, List.length_map, Vector.length_toList]
  have tag : messageType (requestType s) = 1#64 := by
    unfold messageType
    rw [if_pos (show requestType s = (1 : BitVec 8) from ping)]
    rfl
  have canonical : trace = pingCanonical s := exactTrace
  rw [canonical] at encode bound safe
  refine ⟨_, ?_, ⟨c44, sp, scratchKept, tag.symm, ?_, same⟩, bound, ?_⟩
  · have loc : t19.regs.r15 = scratch s := ready.scratchReg
    have all := move.append (contextRead.append (sequenceRead.append
      (encode.append (endArg.append (kindArg.append (jump.append stateArg))))))
    simpa only [pingTrace, Regs.get, loc, ctxReg, List.append_assoc, List.cons_append, List.nil_append] using all
  · rw [lengthEq]
    exact endpoint
  · have readCtx : Granted auth s (readEvent s.rip 19 (scratch s + 8#64) 8) := by
      simpa only [stateLoan, BitVec.add_zero] using
        grant_read_loan entry 19 (stateLoan s) (by simp [readRegions]) 0 8 (show 0 + 8 ≤ 8 by decide)
    have readSeq : Granted auth s (readEvent s.rip 20 (context s + 104#64) 8) := by
      simpa only [sequenceLoan, BitVec.add_zero] using
        grant_read_loan entry 20 (sequenceLoan s) (by simp [readRegions]) 0 8 (show 0 + 8 ≤ 8 by decide)
    have before := grants_cons (grant_plain entry 18) (grants_cons readCtx (grants_cons readSeq (grants_nil _ _)))
    have after := grants_cons (grant_plain entry 22) (grants_cons (grant_plain entry 23)
      (grants_cons (grant_plain entry 24) (grants_cons (grant_plain entry 43) (grants_nil _ _))))
    simpa only [pingTrace, List.append_assoc, List.cons_append, List.nil_append] using
      grants_append before (grants_append safe after)

end Discv5.RequestMessage.X86_64
