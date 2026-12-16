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

theorem Writing.bytes (o : Start l i r code initial) (w : Writing l r code initial 20 (mid r) s)
    (m : BytesMapping (bytesCall initial.pc r.family s) code)
    (g0 : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
    (g1 : s.mem.canRead (sender l+8#64) 8 = true) :
    Replay initial.pc (continuation initial) s (bytesEvents initial.pc (sender l)) (bytesCall initial.pc r.family s) ∧
    Prepared l r code initial 27 (mid r) (bytesCall initial.pc r.family s) ∧
    BytesArgs l r (bytesCall initial.pc r.family s) ∧
    RLPBytes.ARM64.Entry (bytesCall initial.pc r.family s) := by
  have d0 : s.mem.read64 (sender l+8#64) = r.family := by
    exact (w.source o).family
  have path := bytes_call o.entry (w.cursor o g0) w.endpoint g1 d0
  have arg : BytesArgs l r (bytesCall initial.pc r.family s) := by
    refine ⟨⟨o.arch,w.sp,w.live⟩,w.ptr,?_,?_,?_⟩
    · exact congrArg (fun z => z+16#64) w.endpoint
    · change (addressSize r.family).toNat = _
      rw [address_length,addressSize]
      change (if r.family = 4#64 then (4#64) else (16#64)).toNat = _
      split <;> rfl
    · exact w.source o
  exact ⟨path,⟨rfl,w.work,w.endpoint,w.fixed,w.frame,w.stored⟩,arg,
    bytes_entry o.space arg (slice o.space (space_ip r)) m⟩

end Discv5.OnPing.ARM64
