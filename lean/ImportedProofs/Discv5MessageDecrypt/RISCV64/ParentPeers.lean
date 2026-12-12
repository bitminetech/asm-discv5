import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentPrefix

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerLocalPath PeerWrite SamePermission
  ScheduledCopyPath)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 18000

def peerSpan {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (schedule : Nat → Option (PeerWrite layout ordinary)) (tick count : Nat) :
    List (Option (PeerWrite layout ordinary)) := (List.range count).map fun i => schedule (tick + i)

theorem peerSpan_length {layout : TranslatedMemory} {ordinary : Addr → Prop}
    (schedule : Nat → Option (PeerWrite layout ordinary)) (tick count : Nat) :
    (peerSpan schedule tick count).length = count := by simp [peerSpan]

theorem native_join {layout : TranslatedMemory} {ordinary : Addr → Prop} {a b c : RegisterMachine}
    {p q : List (Option (PeerWrite layout ordinary))} {x y : List instruction}
    (first : PeerLocalPath layout ordinary a p x b) (rest : PeerLocalPath layout ordinary b q y c) :
    PeerLocalPath layout ordinary a (p ++ q) (x ++ y) c := by
  induction first with
  | nil => exact rest
  | cons h f _ ih => exact .cons h f (ih rest)

theorem LogicalLocalPath.keeps_wrapper_image {linked : LinkedImage} {base : Addr} {s out : CPU} {block : List Site}
    (steps : LogicalLocalPath linked base s block out)
    (loaded : WrapperLoaded linked base s.mem) (executable : s.mem.canExec base extent = true) :
    WrapperLoaded linked base out.mem ∧ out.mem.canExec base extent = true := by
  induction steps with
  | nil => exact ⟨loaded, executable⟩
  | @cons s out site tail op atSite _ ih =>
    exact ih (no_local_image_write _ _ loaded executable atSite.data)
      ((permitted_step_exec _ s base extent).trans executable)

theorem native_scalar_edge {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {initial cpu : CPU} {start m : RegisterMachine}
    (platform : PeerPlatform layout ordinary start initial) (kind : Target)
    (pc : cpu.pc = callPC linked kind) (loaded : WrapperLoaded linked (wrappedAddress linked) cpu.mem)
    (exec : cpu.mem.canExec (wrappedAddress linked) extent = true)
    (view : VirtualState layout m cpu) (sys : SystemRegistersAgree start m)
    (perm : SamePermission initial cpu) (metadata : RAMFrame ordinary start m)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ after, PeerLocalPath layout ordinary m [peer] [(edge linked kind).instr] after ∧
      VirtualState layout after (enteredState linked kind cpu) ∧
      SystemRegistersAgree m after ∧ RAMFrame ordinary m after := by
  obtain ⟨even, fetch⟩ := localFetchPermissions (member linked kind) pc (wrapper_fits linked)
    (wrapper_aligned linked) loaded exec
  obtain ⟨after, ran, seen, stable, frame, _⟩ :=
    enter_scheduled_child platform linked kind pc loaded view sys perm metadata fetch even peer
  exact ⟨after, ran, seen, stable, frame⟩

end Discv5.MessageDecrypt.RISCV64
