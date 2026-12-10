import Proofs.Discv5SessionPutARM64WriteReadyTransfer
import Proofs.Discv5SessionPutARM64CopyView
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem write_ready_same_view {base stop : Address} (a b : State) (entry : WriteReady base stop a)
    (mem : b.mem = a.mem) (sp : b.sp = a.sp)
    (r21 : b.readReg64 (.gpr 21) = a.readReg64 (.gpr 21))
    (r22 : b.readReg64 (.gpr 22) = a.readReg64 (.gpr 22))
    (r23 : b.readReg64 (.gpr 23) = a.readReg64 (.gpr 23))
    (r28 : b.readReg64 (.gpr 28) = a.readReg64 (.gpr 28)) : WriteReady base stop b := by
  refine ⟨?_,entry.stops,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [mem] using entry.loaded
  · simpa only [mem,r21] using entry.rd0
  · simpa only [mem,r21] using entry.rd1
  · simpa only [mem,r22] using entry.rd2
  · simpa only [mem,r22] using entry.rd3
  · simpa only [mem,r23] using entry.wr0
  · simpa only [mem,r23] using entry.wr1
  · simpa only [mem,r23] using entry.wr2
  · simpa only [mem,r23] using entry.wr3
  · simpa only [mem,r23] using entry.counter
  · simpa only [mem,r28] using entry.clock
  · simpa only [mem,r23] using entry.marker
  · simpa only [r23] using entry.separate
  · simpa [State.spAligned,sp] using entry.aligned
  · simpa only [mem,sp] using entry.saved

def writeEntryProxy (s : State) (slot : Address) : State :=
  { ((((s.writeReg64 (.gpr 21) (s.readReg64 .x3)).writeReg64 (.gpr 22) (s.readReg64 .x4)).writeReg64 (.gpr 23) slot).writeReg64 (.gpr 28) (s.readReg64 .x0)) with
    sp := (Discv5.Bucket.ARM64.stack s).base,
    mem := s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6) }

theorem write_proxy_from_entry {base stop : Address} (s v w : State) (slot : Address)
    (entry : WriteReady base stop (writeEntryProxy s slot))
    (mem : v.mem = s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6))
    (sp : w.sp = (Discv5.Bucket.ARM64.stack s).base)
    (r21 : w.readReg64 (.gpr 21) = s.readReg64 .x3) (r22 : w.readReg64 (.gpr 22) = s.readReg64 .x4)
    (r23 : w.readReg64 (.gpr 23) = slot) (r28 : w.readReg64 (.gpr 28) = s.readReg64 .x0) :
    WriteReady base stop (w.setMem v.mem) := by
  apply write_ready_same_view (writeEntryProxy s slot) (w.setMem v.mem) entry
  · simpa [writeEntryProxy,State.setMem,State.writeReg64] using mem
  · simpa [writeEntryProxy,State.setMem,State.writeReg64] using sp
  · simpa [writeEntryProxy,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using r21
  · simpa [writeEntryProxy,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using r22
  · simpa [writeEntryProxy,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using r23
  · simpa [writeEntryProxy,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using r28
end Discv5.SessionPut.ARM64
