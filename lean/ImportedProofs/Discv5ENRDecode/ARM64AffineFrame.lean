import ImportedProofs.Discv5ENRDecode.ARM64AffineProducts

namespace Discv5.ENRDecode.ARM64.Affine

open Arm64
open Crypto.Secp256k1.PointAffine Crypto.Secp256k1.PointAffine.ARM64
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Curve (after take_span)

set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

variable {b : BitVec 64} {s u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.ARM64.Imported (stack_preserving_sp)
open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)

private theorem saved_sp (c : Invocation b s) :
    (execInstWithSvc noSyscalls enter[0] s).sp = s.sp - 48#64 := by
  have aligned := mask_aligned s.sp c.stackAlignment
  have first : s.mem.canWrite (s.sp - 48#64) 8 = true := by simpa using c.save_writes ⟨0,by decide⟩
  have next : s.mem.canWrite (s.sp - 48#64 + 8#64) 8 = true := c.save_writes ⟨1,by decide⟩
  have addr : s.sp - 48#64 = s.sp + 18446744073709551568#64 := by bv_omega
  rw [addr] at first next ⊢
  simp (config := {decide := true}) [enter,execInstWithSvc,execStp,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.readReg64,State.writeReg64,
    State.setMem,State.advancePC,State.spAligned,aligned,first,next,MemWidth.bytes]

private theorem saved_writes (s : State) (first second : Reg) (off : BitVec 64) :
    (observationAccesses (instructionObservation (.stp .W64 first second (.Offset .sp off)) s)).writes =
    accessBytes ⟨true,s.sp + off,8⟩ ++ (accessBytes ⟨true,s.sp + off + 8#64,8⟩ ++ []) := rfl

private theorem pairs (s t2 t3 : State)
    (p2 : t2.sp = s.sp - 48#64) (p3 : t3.sp = s.sp - 48#64)
    (gap last : InstructionObservation) (pc lr : BitVec 64)
    (e : InstructionObservation) (mem : e ∈ frameReturnEvents pc (s.sp - 48#64) 48#64 lr)
    (a : BitVec 64) (read : a ∈ (observationAccesses e).reads) :
    ∃ earlier ∈ [instructionObservation enter[0] s,gap,instructionObservation enter[2] t2,
      instructionObservation enter[3] t3,last], a ∈ (observationAccesses earlier).writes := by
  rcases List.mem_cons.mp mem with rfl | rest
  · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),?_⟩
    change a ∈ (observationAccesses (instructionObservation (.stp .W64 .x21 .x22 (.Offset .sp 32)) t3)).writes
    rw [saved_writes,p3]
    exact read
  rcases List.mem_cons.mp rest with rfl | rest
  · refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),?_⟩
    change a ∈ (observationAccesses (instructionObservation (.stp .W64 .x19 .x20 (.Offset .sp 16)) t2)).writes
    rw [saved_writes,p2]
    exact read
  rcases List.mem_cons.mp rest with rfl | rest
  · refine ⟨_,List.mem_cons_self,?_⟩
    rw [BitVec.sub_eq_add_neg] at read
    exact read
  rw [List.mem_singleton.mp rest] at read
  exact nomatch read

private theorem frame_reads (c : Invocation b s) (pc lr : BitVec 64)
    (e : InstructionObservation) (mem : e ∈ frameReturnEvents pc (s.sp - 48#64) 48#64 lr)
    (a : BitVec 64) (read : a ∈ (observationAccesses e).reads) :
    ∃ earlier ∈ decodedEvents enter s, a ∈ (observationAccesses earlier).writes := by
  let t1 := execInstWithSvc noSyscalls enter[0] s
  let t2 := execInstWithSvc noSyscalls enter[1] t1
  let t3 := execInstWithSvc noSyscalls enter[2] t2
  have p2 : t2.sp = s.sp - 48#64 :=
    (stack_preserving_sp enter[1] t1 (by decide +kernel)).trans (saved_sp c)
  have p3 : t3.sp = s.sp - 48#64 :=
    (stack_preserving_sp enter[2] t2 (by decide +kernel)).trans p2
  let t4 := execInstWithSvc noSyscalls enter[3] t3
  exact pairs s t2 t3 p2 p3 (instructionObservation enter[1] t1)
    (instructionObservation enter[4] t4) pc lr e mem a read

theorem restore_ready (c : Invocation b s) (close : ClosingReady b s v)
    (stack : v.sp = s.sp - 144#64) (prior : ∀ e ∈ entryEvents s, e ∈ es)
    (mark : BitVec 64 → Bool) (known : BitVec 64 → Prop) :
    ReplayReady mark (after known es) ((decodedEvents leave v).map observationAccesses) := by
  rw [closing_trace v close.aligned close.reads]
  apply keccakReadyWithReads
  intro e mem a read _
  rcases List.mem_cons.mp mem with rfl | rest
  · exact nomatch read
  · have sp : v.sp + 96#64 = s.sp - 48#64 := by rw [stack]; bv_omega
    rw [sp] at rest
    obtain ⟨event,member,wrote⟩ := frame_reads c _ _ _ rest a read
    apply replayWritten_iff.mpr
    have head : event ∈ entryEvents s := by
      rw [entryEvents,decodedEvents_append]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ member))
    exact .inr ⟨_,List.mem_map_of_mem (prior event head),wrote⟩

end Discv5.ENRDecode.ARM64.Affine
