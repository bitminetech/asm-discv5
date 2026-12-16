import Requirements.Discv5StoreBEARM64
import Proofs.Discv5StoreBEARM64Contract

namespace Discv5.PacketEncode.ARM64
open Discv5.Baseline
open Arm64
open Discv5.StoreBE.ARM64

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

/-- The sequence word follows the sixteen-byte WHOAREYOU identity nonce. -/
structure SequenceEffect (base : Addr) (s t : State) (trace : List Observation) : Prop where
  run : Call base s t 43 trace
  live : t.status = .Running
  bytes : t.mem.readBytes (s.readReg64 .x0) 8 = StoreBE.ethlibEncode (s.readReg64 .x1) 8
  keep : keptState t = keptState s
  sp : t.sp = s.sp
  frame : ∀ a, ¬(output s).Contains a → t.mem.cells a = s.mem.cells a
  perm : ∀ a, t.mem.perm a = s.mem.perm a
  entry : Entry base s
  width : (output s).size = 8

theorem sequence_effect (proof : Equal StoreBE.ARM64.requirements)
    {base : Addr} {s : State}
    (entry : Entry base s) (width : (output s).size = 8) :
    ∃ t trace, SequenceEffect base s t trace := by
  have termination := proof.termination
  have reference := proof.reference
  have abi := proof.abi
  have safety := proof.memorySafety
  have concurrent := proof.concurrency
  simp only [StoreBE.ARM64.requirements] at termination reference abi safety concurrent
  obtain ⟨t,tr,run,steps⟩ := (termination base s entry).1
  have data := reference base s t _ tr entry run
  obtain ⟨keep,sp,_⟩ := abi base s t _ tr entry run
  obtain ⟨_,_,frame⟩ := safety base s t _ tr entry run
  have live := ((termination base s entry).2 t steps run.returns).2.2
  have memory : t.mem = s.mem.writeBytes (output s).base
      (StoreBE.encode (s.readReg64 .x1) (output s).size) :=
    ((concurrent base s t _ tr entry run).1 [] (by simp)).symm
  have perm (a : Addr) : t.mem.perm a = s.mem.perm a := by
    rw [memory,writeBytes_perm]
  rw [width] at data run
  exact ⟨t,tr,run,live,data,keep,sp,frame,perm,entry,width⟩

end Discv5.PacketEncode.ARM64
