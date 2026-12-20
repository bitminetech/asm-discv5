import ImportedProofs.Secp256k1Sign.RecordPayloadRunRISCV64
import ImportedProofs.Secp256k1Sign.RecordMountedRISCV64

namespace Discv5.RecordBuild.RISCV64
set_option maxRecDepth 42000
set_option maxHeartbeats 3500000
open Discv5.Baseline (Address)

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerLocalPath)
open Discv5.RLPBytes.RISCV64 (textRegion CodeLoaded)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {s : CPU}
    {entered m : RegisterMachine} {x : Input} {sk : Vector UInt8 32}

open Discv5.RLPUInt.RISCV64.Scheduled (Interleaved)

open Discv5.Reseed.RISCV64 (wordFold)
open Crypto.ARM64.Imported (canRead_write64)

theorem saved_bytes_readable (s : CPU) (q : Addr) (n : Nat) (read : s.mem.canRead q n = true) :
    (openedState s).mem.canRead q n = true := by
  rw [(entry_effect s).memory]
  have keep : ∀ (xs : List (Reg × Nat)) (ram : Memory), ram.canRead q n = true →
      (xs.foldl (wordFold (frameSP s) s.reg) ram).canRead q n = true := by
    intro xs
    induction xs with
    | nil => exact fun _ good => good
    | cons y ys ih => exact fun ram good => ih _ (canRead_write64 _ _ _ _ _ good)
  have mem : saveFrame s = saveLocations.foldl (wordFold (frameSP s) s.reg) s.mem := rfl
  rw [mem]
  exact keep _ _ read

theorem Started.storage (h : Started layout p l x sk s entered m)
    (room : SignSpace (statePtr s) (workPtr s) 2224) :
    RecordBuild.Stable (workPtr s) 2224 0 s.mem (sequenceCPU l s).mem := by
  refine ⟨?_,fun q => (h.ready.perms q).symm,?_⟩
  · intro q off
    change (openedState s).mem.cells q = _
    apply saved_frame_cells
    rintro j hj rfl
    apply off
    apply storage_slice room 112 (by decide)
    unfold workPtr
    bv_omega
  · have direct (a : CPU) : (entryState .sequence l (linkedAddress l) a).mem = a.mem := by
      simp (config := {decide := true}) [entryState,CPU.put]
    rw [sequenceCPU,direct]
    exact saved_bytes_readable s

variable {plan : Policy layout p} {tick : Nat} {z : RegisterMachine}
  {u : CPU} {trace : List RLPUInt.RISCV64.Access} {history : List RoundEvents}

theorem PayloadRun.storage (run : PayloadRun layout p l x sk s entered m plan tick u z trace history)
    (room : SignSpace (statePtr s) (workPtr s) 2224) :
    RecordBuild.Stable (workPtr s) 2224 0 s.mem u.mem := by
  have writes := run.outcome.2.2.2
  cases run with
  | build start =>
    exact (start.storage room).trans (widen_local writes room (by intro no;contradiction))

end Discv5.RecordBuild.RISCV64
