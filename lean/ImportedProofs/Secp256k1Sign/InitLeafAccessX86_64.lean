import ImportedProofs.Secp256k1Sign.InitPublishPairX86_64

namespace Discv5.Zero.X86_64

open X86 Discv5.Baseline

structure InitAccess (grants : Grants) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  codeValid : (codeExtent s).Valid
  outputValid : (outputExtent s).Valid
  returnSlotValid : (returnSlot s).Valid
  separateCode : (codeExtent s).Disjoint (outputExtent s)
  separateReturn : (returnSlot s).Disjoint (outputExtent s)
  linkCanonical : canonical (continuation s) = true
  linkExecutable : grants.executable (continuation s)
  outside : ¬(codeExtent s).Contains (continuation s)
  codeGranted : ∀ a, (codeExtent s).Contains a → grants.executable a ∧ canonical a = true
  outputGranted : ∀ a, (outputExtent s).Contains a → grants.writable a ∧ canonical a = true
  returnGranted : ∀ a, (returnSlot s).Contains a → grants.readable a ∧ canonical a = true

end Discv5.Zero.X86_64

namespace Discv5.Init.X86_64
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 36000
set_option maxHeartbeats 2700000

theorem At.zero_entry {f : Frame} {s : Cpu} {l : LinkLayout} {e : Edge} {g}
    (h : At f s (site e)) (aligned : (f.sp - 8#64).toNat % 16 = 8)
    (a : Discv5.Zero.X86_64.InitAccess g (invoke l f e s)) :
    Discv5.Zero.X86_64.Entry g (invoke l f e s) := by
  have sp : (invoke l f e s).regs.rsp = f.sp - 8#64 := congrArg (· - 8#64) h.stack
  exact {a with live := h.live, forward := h.direction, stackAligned := by rw [sp];exact aligned}

end Discv5.Init.X86_64

namespace Discv5.Copy.X86_64

open X86 Discv5.Baseline

structure InitAccess (g : Grants) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  codeValid : (code s).Valid
  sourceValid : (source s).Valid
  destinationValid : (destination s).Valid
  stackValid : (stack s).Valid
  separate : (source s).Disjoint (destination s)
  separateCode : (code s).Disjoint (destination s)
  separateStack : (stack s).Disjoint (destination s)
  canonicalReturn : canonical (continuation s) = true
  externalReturn : ¬(code s).Contains (continuation s)
  returnExecutable : g.executable (continuation s)
  codeGrant : ∀ a, (code s).Contains a → g.executable a
  sourceGrant : ∀ a, (source s).Contains a → g.readable a
  stackGrant : ∀ a, (stack s).Contains a → g.readable a
  destinationGrant : ∀ a, (destination s).Contains a → g.writable a

end Discv5.Copy.X86_64

namespace Discv5.Init.X86_64
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 36000
set_option maxHeartbeats 2700000

theorem At.copy_entry {f : Frame} {s : Cpu} {l : LinkLayout} {e : Edge} {g}
    (h : At f s (site e)) (aligned : (f.sp - 8#64).toNat % 16 = 8)
    (a : Discv5.Copy.X86_64.InitAccess g (invoke l f e s)) :
    Discv5.Copy.X86_64.Entry g (invoke l f e s) := by
  have sp : (invoke l f e s).regs.rsp = f.sp - 8#64 := congrArg (· - 8#64) h.stack
  exact {a with live := h.live, dfClear := h.direction, stackAligned := by rw [sp];exact aligned}

end Discv5.Init.X86_64
