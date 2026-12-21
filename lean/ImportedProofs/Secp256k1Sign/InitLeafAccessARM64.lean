import ImportedProofs.Secp256k1Sign.InitPublishPairARM64

namespace Discv5.Zero.ARM64

open Arm64 Discv5.Baseline

structure InitAccess (s : State) : Prop where
  loaded : ImageLoaded s.pc s.mem
  writable : s.mem.canWrite (destination s) (size s) = true
  away : ∀ a, Within s.pc 40 a → ¬ Within (destination s) (size s) a
  text : Region.Valid ⟨s.pc, 40⟩
  output : Region.Valid ⟨destination s, size s⟩
  outside : ¬ Within s.pc 40 (continuation s)
  back : (continuation s).toNat % 4 = 0
  execute : s.mem.canExec (continuation s) 4 = true

end Discv5.Zero.ARM64

namespace Discv5.Init.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 36000
set_option maxHeartbeats 2700000

theorem At.zero_entry {f : Frame} {s : State} {l : LinkLayout} {e : Edge}
    (h : At f s (site e)) (aligned : f.sp.toNat % 16 = 0)
    (a : Discv5.Zero.ARM64.InitAccess (invoke l f e s)) :
    Discv5.Zero.ARM64.Entry (invoke l f e s) := by
  have sp : (invoke l f e s).sp = f.sp := h.stack
  exact ⟨⟨⟨a.loaded,h.live,a.outside⟩,rfl,a.writable,a.away⟩,
    a.text,a.output,by rw [sp];exact aligned,a.back,a.execute⟩

end Discv5.Init.ARM64

namespace Discv5.Copy.ARM64

open Arm64 Discv5.Baseline

structure InitAccess (s : State) : Prop where
  loaded : ImageLoaded s.pc s.mem
  writable : s.mem.canWrite (destination s) (size s) = true
  readable : s.mem.canRead (source s) (size s) = true
  separate : ∀ a, Within (source s) (size s) a → ¬ Within (destination s) (size s) a
  away : ∀ a, Within s.pc 48 a → ¬ Within (destination s) (size s) a
  text : Region.Valid ⟨s.pc, 48⟩
  input : Region.Valid ⟨source s, size s⟩
  output : Region.Valid ⟨destination s, size s⟩
  outside : ¬ Within s.pc 48 (continuation s)
  back : (continuation s).toNat % 4 = 0
  execute : s.mem.canExec (continuation s) 4 = true

end Discv5.Copy.ARM64

namespace Discv5.Init.ARM64
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 36000
set_option maxHeartbeats 2700000

theorem At.copy_entry {f : Frame} {s : State} {l : LinkLayout} {e : Edge}
    (h : At f s (site e)) (aligned : f.sp.toNat % 16 = 0)
    (a : Discv5.Copy.ARM64.InitAccess (invoke l f e s)) :
    Discv5.Copy.ARM64.Entry (invoke l f e s) := by
  have sp : (invoke l f e s).sp = f.sp := h.stack
  exact ⟨⟨⟨a.loaded,h.live,a.outside⟩,rfl,a.writable,a.readable,a.away,a.separate⟩,
    a.text,a.input,a.output,by rw [sp];exact aligned,a.back,a.execute⟩

end Discv5.Init.ARM64
