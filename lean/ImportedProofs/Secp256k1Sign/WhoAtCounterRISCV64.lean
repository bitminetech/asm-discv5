import ImportedProofs.Secp256k1Sign.WhoSenderEntryRISCV64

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

noncomputable def senderResult (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (s : CPU) (z : RegisterMachine) := afterID p a (invoke r .copyId .copyId s) z

structure AtCounter (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m n z w : RegisterMachine) (ev : List Copy.RISCV64.Access) : Prop where
  start : SenderStart r p i j pt keys sig s m n
  run : Copy.RISCV64.Call (target r.link r.initial.pc .copyId) n z ev
  issued : Invoked r 99 .storeCounter .storeCounter (senderResult r p a s z) z w
  call : CounterCall r.link r.initial i j (counterEntry r.link r.initial (senderResult r p a s z))
  data : ReadyCounter i pt keys sig (counterEntry r.link r.initial (senderResult r p a s z)).mem
  kept : Intact r.initial i (counterEntry r.link r.initial (senderResult r p a s z))

theorem SenderStart.advance (h : SenderStart r p i j pt keys sig s m n)
    (rights : SenderRights r p a i n) (run : Copy.RISCV64.Call (target r.link r.initial.pc .copyId) n z ev) :
    ∃ w, AtCounter r p a i j pt keys sig s m n z w ev := by
  have start := h.issued.running
  have first := h.kept
  have view : VirtualState (translation p a.seen a.owned) n (invoke r .copyId .copyId s) := by
    rw [rights.map]
    exact start.mapped
  obtain ⟨area,link,u,old,tr,grant,draw,ready⟩ := h.draw
  obtain ⟨frame,call,offer⟩ := h.call.to_counter ready first.valid h.input grant draw
    h.prior view rights.visible rights.unique rights.grant run
  obtain ⟨_,ip,moved⟩ := h.call.leave view.regs frame.mapped.regs rights.grant run
  have room := first.valid.room
  have dst : Within (i.layout.outgoingId) i.layout.scratch :=
    SendMessage.offset_within (off := 1240) (n := 32) first.valid.scratch.1 (by omega) (by decide)
  obtain ⟨live,next⟩ := start.after_copy first rights.map rights.ram rights.clear dst.1 moved frame
  obtain ⟨w,issued⟩ := live.invoke 99 plain_store_counter ip
  exact ⟨w,h,run,issued,call,offer,next.change (plain_store_counter.invoke_mem r (senderResult r p a s z))⟩

theorem SenderStart.pair (x : SenderStart r p i j pt keys sig s m n)
    (y : SenderStart d p k j qt keys' sig' t m' n')
    (left : SenderRights r p a i n) (right : SenderRights d p b k n')
    (common : Common r d) (pub : SearchPublic i k) :
    ∃ z z' w w' ev, AtCounter r p a i j pt keys sig s m n z w ev ∧
      AtCounter d p b k j qt keys' sig' t m' n' z' w' ev ∧ ev.length = 226 ∧
      invokeEvents r .copyId s = invokeEvents d .copyId t ∧
      invokeEvents r .storeCounter (senderResult r p a s z) = invokeEvents d .storeCounter (senderResult d p b t z') := by
  have rhs := y.call
  rw [← common.link] at rhs
  have sp : frameSP r.initial = frameSP d.initial := by rw [frameSP,frameSP,common.stack]
  have reg := x.issued.running.mapped.regs
  have same := x.call.same rhs common.pc sp pub reg y.issued.running.mapped.regs
  have grant := right.grant
  rw [← common.pc,← common.link] at grant
  obtain ⟨z,z',ev,one,two,_,_,bound⟩ := copy_pair left.grant grant same
  rw [common.pc,common.link] at two
  obtain ⟨w,first⟩ := x.advance left one
  obtain ⟨w',second⟩ := y.advance right two
  change ev.length = 7 * (Copy.RISCV64.count n).toNat + 2 at bound
  rw [(x.call.args reg).2.2.1] at bound
  refine ⟨z,z',w,w',ev,first,second,bound,plain_copy_id.events common ?_,plain_store_counter.events common ?_⟩
  · rw [x.issued.site,y.issued.site,common.pc]
  · rw [first.issued.site,second.issued.site,common.pc]

end Discv5.OnWhoareyou.RISCV64
