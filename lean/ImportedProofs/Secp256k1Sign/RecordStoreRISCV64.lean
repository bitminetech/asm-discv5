import ImportedProofs.Secp256k1Sign.RecordDispatchRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerLocalPath
  applyPeer_effects applyHistory applyHistory_system applyHistory_frame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u v : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

open Discv5.Baseline (Region)
open Discv5.RLPBytes.RISCV64 (textRegion)
open Discv5.Reseed.RISCV64 (SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure Writable (l : LinkLayout) (state : Addr) (initial : CPU) : Prop where
  dataOnly : ∀ q, (⟨state,2096⟩ : Region).Contains q → (initial.mem.perm q).x = false
  apart : ∀ q, (textRegion (bytePC l)).Contains q → ¬(⟨state,2096⟩ : Region).Contains q
  length : (Access.write (state + 184) .double).permitted initial.mem = true

theorem Ready.update (a : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (w : Writable l state initial)
    (map : VirtualState layout u t) (sys : SystemRegistersAgree m u) (ram : RAMFrame p.ordinary m u)
    (perms : SamePermission s t)
    (outside : ∀ q, ¬(⟨state,2096⟩ : Region).Contains q → t.mem.read8 q = s.mem.read8 q) :
    Ready layout p l initial entered t u := by
  apply a.retained os map sys ram perms
  · intro q exec
    apply outside
    intro inside
    rw [← a.perms,w.dataOnly q inside] at exec
    contradiction
  · exact fun q seen => outside q (w.apart q seen)

def publishing (l : LinkLayout) (s : CPU) :=
  entryState .publish l (linkedAddress l) (execute publishArgs s)

theorem Ready.stored (a : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered) (w : Writable l state initial)
    (map : VirtualState layout u t) (sys : SystemRegistersAgree m u) (ram : RAMFrame p.ordinary m u)
    {len : Addr} (same : t.mem = s.mem.write64 (state + 184) len) :
    Ready layout p l initial entered t u := by
  apply a.update os w map sys ram
  · intro q
    rw [same]
    simp [Arm64.Memory.write64]
  · intro q off
    rw [same]
    apply Crypto.ARM64.Imported.read8_write64_outside_ne
    intro j eq
    apply off
    rw [eq,BitVec.add_assoc,show (184 : Addr) = BitVec.ofNat 64 184 from rfl,← BitVec.ofNat_add]
    exact offset_in os.stateValid (by omega)

theorem Ready.publish_dispatch {e : Edge} {code : List Site} {t : CPU} {bs : Bytes} (a : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered) (w : Writable l state initial)
    (steps : LogicalLocalPath l (linkedAddress l) s code t)
    (site : t.pc = linkedAddress l + BitVec.ofNat 64 (callSite l e).offset)
    (store : t.mem = s.mem.write64 (state + 184) (BitVec.ofNat 64 bs.length))
    (plan : Policy layout p) (tick : Nat) :
    ∃ u, Dispatch layout p l e plan tick s code m u ∧
      Ready layout p l initial entered (entryState e l (linkedAddress l) t) u := by
  obtain ⟨mid,path,view,sys,ram⟩ := steps.scheduled os.wrapper a.view a.sys a.perms a.ram _ (window_length plan tick _)
  have ready := a.stored os w view sys ram store
  obtain ⟨out,call,mapped,system,frame,kept,fetch⟩ :=
    ready.caller.call e os.wrapper site ready.view ready.sys ready.perms ready.ram
      (plan (tick+code.length))
  exact ⟨out,⟨⟨mid,path,call⟩,fetch,path.nativeEffects.trans ((applyPeer_effects _ _).trans kept)⟩,
    ready.move os mapped system frame rfl⟩

theorem Ready.copied {bs : Bytes} (a : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered) (w : Writable l state initial)
    (map : VirtualState layout u t) (sys : SystemRegistersAgree m u) (ram : RAMFrame p.ordinary m u)
    (fit : bs.length ≤ 300) (same : t.mem = s.mem.writeBytes (state + 192) bs) :
    Ready layout p l initial entered t u := by
  apply a.update os w map sys ram
  · intro q
    rw [same,Copy.ARM64.writeBytes_perm]
  · intro q off
    rw [same]
    apply Crypto.ARM64.Imported.read8_of_cell
    apply Copy.ARM64.writeBytes_outside
    rintro ⟨j,hj,eq⟩
    apply off
    rw [eq,BitVec.add_assoc,show (192 : Addr) = BitVec.ofNat 64 192 from rfl,← BitVec.ofNat_add]
    exact offset_in os.stateValid (by omega)

end Discv5.RecordBuild.RISCV64
