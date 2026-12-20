import Proofs.Discv5IDVerifyRISCV64Schedule

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (LinkedImage NativeEntry HashSchedule PrefixGeometry WrapperLoaded
  PlatformCopy RawDigestLoans wrappedAddress physicalWritable stackExtent)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission PeerPlatform PeerWrite applyPeer
  frame_widen)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

/-- The callee sees the same virtual bytes and physical backing as its caller.
Only the bytes its contract permits it to write count as owned for this call. -/
def hashLayout (outer : TranslatedMemory) (s : CPU) : TranslatedMemory where
  backing := outer.backing
  observed := outer.observed
  owned p := outer.owned p ∧ physicalWritable outer s p

def hashPeer {outer : TranslatedMemory} {ordinary : Addr → Prop} (s : CPU)
    (peer : PeerWrite outer ordinary) : PeerWrite (hashLayout outer s) ordinary where
  physical := peer.physical
  byte := peer.byte
  writable := peer.writable
  apart := peer.apart
  outsideOwned := fun owns => peer.outsideOwned owns.1

theorem apply_hashPeer {outer : TranslatedMemory} {ordinary : Addr → Prop} (s : CPU)
    (native : RegisterMachine) (peer : Option (PeerWrite outer ordinary)) :
    applyPeer native (peer.map (hashPeer s)) = applyPeer native peer := by
  cases peer <;> rfl

def hashScheduleFromOuter {outer : TranslatedMemory} {ordinary : Addr → Prop}
    (linked : LinkedImage) (s : CPU) (env : Nat → Option (PeerWrite outer ordinary)) (tick : Nat) :
    HashSchedule (hashLayout outer s) ordinary linked s :=
  hashScheduleAt linked s (fun i => (env i).map (hashPeer s)) tick

theorem hash_scope_view {outer : TranslatedMemory} {native : RegisterMachine} {s cpu : CPU} :
    VirtualState (hashLayout outer s) native cpu ↔ VirtualState outer native cpu :=
  ⟨fun h => ⟨h.regs, h.ram⟩, fun h => ⟨h.regs, h.ram⟩⟩

theorem hash_scope_frame {outer : TranslatedMemory} {s : CPU} {before after : RegisterMachine}
    (frame : RAMFrame (hashLayout outer s).owned before after) :
    RAMFrame outer.owned before after :=
  frame_widen frame (fun _ h => h.1)

structure HashLoad (outer : TranslatedMemory) (ordinary : Addr → Prop) (placement : Placement)
    (linked : LinkedImage) (entered : RegisterMachine) (initial s : CPU) : Prop where
  geometry : PrefixGeometry s
  stack : stackExtent s ≤ (s.reg 2).toNat
  count : (s.reg 11).toNat ≤ 304
  returnEven : (s.reg 1).toNat % 2 = 0
  pc : s.pc = wrappedAddress linked
  code : WrapperLoaded linked (wrappedAddress linked) s.mem
  executable : s.mem.canExec (wrappedAddress linked) 104 = true
  platform : PeerPlatform (hashLayout outer s) ordinary entered initial
  copy : ∀ native, SystemRegistersAgree entered native → RAMFrame ordinary entered native →
    PlatformCopy (hashLayout outer s) ordinary placement linked s native
  digest : ∀ native, RawDigestLoans (hashLayout outer s) ordinary linked s native
  output : ∀ i : Fin 32, outer.observed (s.reg 12 + BitVec.ofNat 64 i.val)

theorem HashLoad.nativeEntry {outer : TranslatedMemory} {ordinary : Addr → Prop} {placement : Placement}
    {linked : LinkedImage} {entered native : RegisterMachine} {initial s : CPU}
    (loader : HashLoad outer ordinary placement linked entered initial s)
    (entry : VirtualState outer native s)
    (system : SystemRegistersAgree entered native) (permission : SamePermission initial s)
    (memory : RAMFrame ordinary entered native) :
    NativeEntry (hashLayout outer s) ordinary placement linked s native := by
  have platform : PeerPlatform (hashLayout outer s) ordinary native s :=
    ⟨fun m same => loader.platform.native m (system.trans same), loader.platform.ownsOrdinary,
      fun m cpu same rights frame view =>
        loader.platform.ram m cpu (system.trans same) (fun p => (permission p).trans (rights p))
          (memory.trans frame) view⟩
  refine ⟨loader.geometry, loader.stack, loader.count, loader.returnEven, loader.pc, loader.code,
    loader.executable, platform, hash_scope_view.mpr entry, loader.copy native system memory, loader.digest native, loader.output, ?_⟩
  exact fun _ owned => owned.2

end Discv5.IDVerify.RISCV64
