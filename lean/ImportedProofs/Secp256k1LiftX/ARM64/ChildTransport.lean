import ImportedProofs.Secp256k1LiftX.ARM64.LeafReplay
import ImportedProofs.Discv5MessageDecrypt.ARM64.PermissionReplay

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow viewMemory viewMemory_refines viewMemory_scoped)

def Child.scope (child : Child) (base : Word) (s : Arm64.State) : BorrowScope :=
  match child with
  | .mul => Crypto.P256.ModMul.ARM64.scopeAt (childAddress base .mul) s
  | .pow => Crypto.P256.ModPow.ARM64.scopeAt (powAddress base) s
  | .add => Crypto.P256.ModAdd.ARM64.scopeAt 104 (childAddress base .add) s
  | .sub => Crypto.P256.ModSub.ARM64.scopeAt 104 (childAddress base .sub) s

noncomputable def Child.view (child : Child) (base : Word) (s : Arm64.State) : Arm64.State :=
  s.setMem (viewMemory (child.scope base s) s.mem)

theorem Child.view_scope (child : Child) (base : Word) (s : Arm64.State) :
    child.scope base (child.view base s) = child.scope base s := by
  cases child <;> rfl

theorem Child.view_projection (child : Child) (base : Word) (s : Arm64.State) :
    CPUProjection (child.view base s) = CPUProjection s := by cases s; rfl

structure ChildEffect (before serial out : Arm64.State) (parent child : BorrowScope) : Prop where
  cpu : CPUProjection serial = CPUProjection out
  memory : PermissionRefines child.protected serial.mem out.mem
  frame : ∀ p, parent.protected p → ¬child.exclusive p → out.mem.cells p = before.mem.cells p

theorem Child.transport (child : Child) {base : Word} {s serial : Arm64.State}
    {events : List InstructionObservation} {parent : BorrowScope}
    (run : LinkedExecution (images base) (child.view base s) events serial)
    (loans : ChildBorrow parent (child.scope base s))
    (stable : ∀ p, (child.scope base s).protected p → s.mem.isLazyFree p = false)
    (world : BorrowEnvironment parent (fun _ => True)) (tick : Nat) :
    ∃ out, LinkedSchedule (images base) world tick s events out ∧
      ChildEffect s serial out parent (child.scope base s) := by
  have permit : ScopedPermissions (child.scope base s) (child.view base s).mem :=
    viewMemory_scoped (child.scope base s) s.mem
  have memory : PermissionRefines (child.scope base s).protected (child.view base s).mem s.mem :=
    viewMemory_refines (child.scope base s) s.mem stable
  obtain ⟨out, replay, cpu, correspondence, frame⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined run loans world permit tick s
      (child.view_projection base s) memory
  exact ⟨out, replay, ⟨cpu, correspondence, frame⟩⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
