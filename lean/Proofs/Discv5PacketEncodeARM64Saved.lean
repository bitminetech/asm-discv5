import Proofs.Discv5PacketEncodeARM64Epilogue

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (slot pushed)

set_option maxRecDepth 30000
set_option maxHeartbeats 2100000

theorem sizing_frame (base : Addr) (s : State) (message cap : Addr) :
    let t := sizingState base s message cap
    t.mem = s.mem ∧ t.sp = s.sp := by
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  obtain ⟨_,_,_,sp,mem⟩ := total_result a message
  have same : c.mem = s.mem := mem
  have ptr : c.sp = s.sp := sp
  dsimp only [sizingState]
  split
  · exact ⟨same,ptr⟩
  · obtain ⟨_,_,_,_,keepSP,keepMem⟩ := capacity_result base c cap
    exact ⟨keepMem.trans same,keepSP.trans ptr⟩

theorem preflight_frame (base : Addr) (s : State) (n message cap : Addr) :
    let t := preflightState base s n message cap
    t.mem = s.mem ∧ t.sp = s.sp := by
  obtain ⟨mem,sp,_⟩ := auth_preserves base s n
  unfold preflightState
  cases authWord (s.readReg64 (.gpr 24)) n with
  | none => exact ⟨mem,sp⟩
  | some len =>
    obtain ⟨m,p⟩ := sizing_frame base (authState base s n) message cap
    exact ⟨m.trans mem,p.trans sp⟩

theorem saved_after {initial : State} {calls : CallWords} (flag n message cap : Addr)
    (readable : ∀ k < 12, (spilled initial).canRead (slot (privateSP initial) k) 8 = true)
    (image : ImageLoaded initial.pc calls (spilled initial)) :
    let t := preflightState initial.pc (inputs (pushed initial 6) flag) n message cap
    SavedFrame calls initial t.mem ∧ t.sp = initial.sp - 2448#64 := by
  obtain ⟨mem,sp⟩ := preflight_frame initial.pc (inputs (pushed initial 6) flag) n message cap
  obtain ⟨_,frame,stored,_⟩ := setup_cursor initial
  obtain ⟨_,_,_,_,_,_,_,_,ptr,same⟩ := input_abi (pushed initial 6) flag
  have exactMem : (inputs (pushed initial 6) flag).mem = spilled initial := same.trans stored
  constructor
  · rw [mem,exactMem]
    exact ⟨image,fun _ _ => rfl,readable⟩
  · rw [sp,ptr,frame]
    change initial.sp - 96#64 - 2352#64 = _
    rw [BitVec.sub_sub]; rfl

end Discv5.PacketEncode.ARM64
