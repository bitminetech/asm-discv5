import ImportedProofs.Secp256k1Sign.WhoPutKeepRISCV64

import ImportedProofs.Secp256k1Sign.WhoStoredRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.SendMessage (Within)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (projectedCPU projectedMemory)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {keys keys' : SessionKeys} {sig sig' : ByteArray} {v : CPU} {w w' : RegisterMachine}

open Discv5.SessionPut.RISCV64 (Entry Completed stack stackPointer OwnedPhysical functional)
open Discv5.RecordChange.RISCV64 (project)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

variable {q : Placement} {tr : List SessionPut.RISCV64.Access}

structure AfterPut (r : Runtime layout ordinary) (i : Input) (j : Nat) (keys : SessionKeys)
    (s t : CPU) (n : RegisterMachine) : Prop where
  live : Running r n t
  active : HeaderActive r.initial i j t
  pc : t.pc = r.initial.pc + 272
  selected : t.reg 10 = (chosenSlot i).base
  stored : Stored i keys s.mem t.mem
  kept : Intact r.initial i t

theorem PutStart.leave (h : PutStart r p a i j pt keys sig s m)
    (run : Completed (target r.link r.initial.pc .install) m n tr) :
    AfterPut r i j keys s (projection layout n s) n := by
  have rights := h.rights
  have start := h.view
  have proj := put_projection start rights.entry run
  have stop : VirtualState (translation p a.seen a.owned) n (projection layout n s) := by
    rw [← rights.map]
    exact proj.mapped
  obtain ⟨active,ip,selected,stored⟩ := h.call.stored h.kept.valid h.input h.wait h.offer
    rights.sub rights.visible rights.unique start stop rights.entry run
  rw [rights.map,rights.ram] at proj
  refine ⟨h.live.resume proj ?_,active,ip,selected,stored,h.kept.valid,
    h.kept.queue.trans ⟨h.kept.valid.actions.1,fun x hit => h.frame run x (.inr (.inl hit))⟩,
    fun x hit => (h.frame run x (.inl hit)).trans (h.kept.saved x hit)⟩
  intro x exec
  rw [← h.live.permission] at exec
  exact h.frame run x (.inr (.inr exec))

theorem PutStart.positions (h : PutStart r p a i j pt keys sig s m) :
    stackPointer m = frameSP r.initial ∧ LogDistance.RISCV64.link m = r.initial.pc + 272 := by
  have top : m.regs.get? .x2 = some (s.reg 2) := reg_eq (h.view.regs.gprs 2)
  have back : m.regs.get? .x1 = some (s.reg 1) := reg_eq (h.view.regs.gprs 1)
  exact ⟨(Option.some.inj (h.rights.entry.stackReg.symm.trans top)).trans h.call.stack,
    by rw [LogDistance.RISCV64.link,back,Option.getD_some,h.call.back]⟩

theorem PutStart.pair (x : PutStart r p a i j pt keys sig s m)
    (y : PutStart d q b k j qt keys' sig' t m') (common : Common r d) (pub : CachePublic i k) :
    ∃ n n' tr, Completed (target r.link r.initial.pc .install) m n tr ∧
      Completed (target d.link d.initial.pc .install) m' n' tr ∧
      AfterPut r i j keys s (projection layout n s) n ∧
      AfterPut d k j keys' t (projection other n' t) n' ∧ tr.length ≤ 155945 := by
  have second := y.rights.entry
  rw [← common.pc,← common.link] at second
  obtain ⟨n,n',tr,one,two,bound⟩ := put_pair x.rights.entry second
    (x.call.args x.view.regs) (y.call.args y.view.regs) x.offer_view.session y.offer_view.session
    (by rw [x.positions.1,y.positions.1,frameSP,frameSP,common.stack])
    (by rw [x.positions.2,y.positions.2,common.pc]) pub
  rw [common.link,common.pc] at two
  exact ⟨n,n',tr,one,two,x.leave one,y.leave two,bound⟩

end Discv5.OnWhoareyou.RISCV64
