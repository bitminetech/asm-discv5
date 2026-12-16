import ImportedProofs.Discv5OnPing.ARM64Result

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open PacketEncode.ARM64 (fixedRegs)

theorem Writing.port (o : Start l i r code initial) (w : Writing l r code initial 27 (tail r) s)
    (m : ScalarMapping (portCall initial.pc r.portWord s) code)
    (g0 : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
    (g1 : s.mem.canRead (sender l+0#64) 8 = true) :
    Replay initial.pc (continuation initial) s (portEvents initial.pc (sender l)) (portCall initial.pc r.portWord s) ∧
    Prepared l r code initial 29 (tail r) (portCall initial.pc r.portWord s) ∧
    ScalarArgs l (tail r) r.portWord (portCall initial.pc r.portWord s) ∧
    RLPUInt.ARM64.Entry (portCall initial.pc r.portWord s) := by
  have d0 : s.mem.read64 (sender l+0#64) = r.portWord := by
    rw [BitVec.add_zero]
    exact (w.source o).port
  have path := port_call o.entry (w.cursor o g0) w.endpoint g1 d0
  have arg : ScalarArgs l (tail r) r.portWord (portCall initial.pc r.portWord s) := by
    exact ⟨⟨o.arch,w.sp,w.live⟩,w.ptr,rfl⟩
  exact ⟨path,⟨rfl,w.work,w.endpoint,w.fixed,w.frame,w.stored⟩,arg,
    scalar_entry o.space arg (slice o.space (space_port r)) m⟩

end Discv5.OnPing.ARM64
