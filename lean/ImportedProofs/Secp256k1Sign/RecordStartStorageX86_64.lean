import ImportedProofs.Secp256k1Sign.RecordPayloadRunX86_64
import ImportedProofs.Secp256k1Sign.RecordMountedX86_64

namespace Discv5.RecordBuild.X86_64
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000
open Discv5.Baseline (Address)

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : LinkLayout} {s : Cpu} {x : Input} {sk : Vector UInt8 32}

theorem byteView_rights (u v : Mem) (a : Val) (size : Nat) : (byteView u).canRead a size = (byteView v).canRead a size := by
  have perm (p : Val) : (byteView u).perm p = (byteView v).perm p := rfl
  have lazyFlag (p : Val) : (byteView u).isLazyFree p = (byteView v).isLazyFree p := rfl
  have p (q : Val) (n : Nat) : (byteView u).allPerm (·.r) q n = (byteView v).allPerm (·.r) q n := by
    induction n generalizing q with
    | zero => rfl
    | succ _ ih => simp only [Arm64.Memory.allPerm,perm,ih]
  have f (q : Val) (n : Nat) : (byteView u).allNoLazyFree q n = (byteView v).allNoLazyFree q n := by
    induction n generalizing q with
    | zero => rfl
    | succ _ ih => simp only [Arm64.Memory.allNoLazyFree,lazyFlag,ih]
  rw [Arm64.Memory.canRead,Arm64.Memory.canRead,p,f]


theorem Started.storage (h : Started l x sk s)
    (room : SignSpace (statePtr s) (workPtr s) 1992) :
    RecordBuild.Stable (workPtr s) 1992 56 (byteView s.mem) (byteView (sequenceCall l s).mem) := by
  rw [h.reached.memory]
  refine ⟨?_,fun _ => rfl,fun q n read => (byteView_rights _ s.mem q n).trans read⟩
  intro q off
  have saved : 48 ≤ (q - savedBase s).toNat := by
    by_contra! hit
    apply off
    right
    refine ⟨2120 + (q - savedBase s).toNat,by omega,?_⟩
    simp only [workPtr,savedBase,Regs.get]
    bv_omega
  have link : 8 ≤ (q - (s.regs.rsp - 2176#64)).toNat := by
    by_contra! hit
    apply off
    apply storage_slice room 8 (by decide)
    unfold workPtr
    bv_omega
  have away := frame_saved_outside .entry s _ saved
  rw [frame_saved_memory] at away
  simp only [byteView,Arm64.Memory.ofFn,store64_outside _ _ _ _ link,away]

variable {a : RLPUInt.X86_64.Authority} {auth : RLPBytes.X86_64.Authority}
  {u : Cpu} {trace : List RLPUInt.X86_64.Access} {history : List RoundEvents}

theorem PayloadRun.storage (run : PayloadRun a auth l x sk s u trace history)
    (room : SignSpace (statePtr s) (workPtr s) 1992) :
    RecordBuild.Stable (workPtr s) 1992 56 (byteView s.mem) (byteView u.mem) := by
  have writes := run.outcome.2.2
  cases run with
  | build start =>
    exact (start.storage room).trans (widen_local writes room (by intro;decide))

end Discv5.RecordBuild.X86_64
