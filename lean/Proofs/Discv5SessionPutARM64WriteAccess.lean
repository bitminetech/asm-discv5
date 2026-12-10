import Proofs.Discv5SessionPutARM64WriteView
import Proofs.Discv5SessionPutARM64Prologue
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- Caller-visible access conditions for the final six slot writes and their sources. -/
structure WriteAccess (base stop : Address) (s : State) (slot : Address) : Prop where
  loaded : ImageLoaded base s.mem
  stops : ∀ i : Site, 43 ≤ i.val → i.val ≤ 59 → sitePC base i ≠ stop
  codeStack : ∀ (i : Site) (j : Nat), j < 4 → ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 (sitePC base i + BitVec.ofNat 64 j)
  rd0 : s.mem.canRead (s.readReg64 .x3) 8 = true
  rd1 : s.mem.canRead (s.readReg64 .x3+8#64) 8 = true
  rd2 : s.mem.canRead (s.readReg64 .x4) 8 = true
  rd3 : s.mem.canRead (s.readReg64 .x4+8#64) 8 = true
  wr0 : s.mem.canWrite (slot+72#64) 8 = true
  wr1 : s.mem.canWrite (slot+72#64+8#64) 8 = true
  wr2 : s.mem.canWrite (slot+88#64) 8 = true
  wr3 : s.mem.canWrite (slot+88#64+8#64) 8 = true
  counter : s.mem.canWrite (slot+104#64) 8 = true
  clock : s.mem.canRead (s.readReg64 .x0+24#64) 8 = true
  marker : s.mem.canWrite (slot+64#64) 8 = true
  separate : ∀ (i : Site) (j : Nat), j < 4 → ∀ off ∈ [64,72,80,88,96,104],
      ¬Discv5.Zero.ARM64.Within (slot+BitVec.ofNat 64 off) 8 (sitePC base i + BitVec.ofNat 64 j)
  aligned : (Discv5.Bucket.ARM64.stack s).base.toNat % 16 = 0
  saved : ∀ j < 12, s.mem.canRead ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)) 8 = true

theorem write_proxy_of_access {base stop : Address} (s : State) (slot : Address)
    (h : WriteAccess base stop s slot) : WriteReady base stop (writeEntryProxy s slot) := by
  have reads := Discv5.Bucket.ARM64.write_bytes_preserves_read s.mem (Discv5.Bucket.ARM64.stack s).base
  have writes (a : Address) : (s.mem.writeBytes (Discv5.Bucket.ARM64.stack s).base (Discv5.Bucket.ARM64.savedBytes s 6)).canWrite a 8 = s.mem.canWrite a 8 := by
    exact Discv5.Copy.ARM64.writeBytes_allPerm _ _ _ _ _ _
  refine ⟨?_,h.stops,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [writeEntryProxy,State.writeReg64] using prologue_image_after 6 (by decide) h.loaded h.codeStack
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using reads _ _ 8 h.rd0
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using reads _ _ 8 h.rd1
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using reads _ _ 8 h.rd2
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using reads _ _ 8 h.rd3
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,writes] using h.wr0
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,writes] using h.wr1
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,writes] using h.wr2
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,writes] using h.wr3
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,writes] using h.counter
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using reads _ _ 8 h.clock
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,writes] using h.marker
  · simpa [writeEntryProxy,State.writeReg64,State.readReg64,RegFile.read,RegFile.write] using h.separate
  · apply Discv5.Bucket.ARM64.sp_aligned
    simpa [writeEntryProxy,State.writeReg64] using h.aligned
  · intro j hj
    simpa [writeEntryProxy,State.writeReg64] using reads _ _ 8 (h.saved j hj)
end Discv5.SessionPut.ARM64
