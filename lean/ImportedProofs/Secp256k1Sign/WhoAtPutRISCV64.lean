import ImportedProofs.Secp256k1Sign.WhoCopyFrameRISCV64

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

noncomputable def pointResult (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (s : CPU) (z : RegisterMachine) := afterID p a (invoke r .copyPoint .copyPoint s) z

structure AtPut (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (j : Nat) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m n z w : RegisterMachine) (ev : List Copy.RISCV64.Access) : Prop where
  start : OfferStart r i j pt keys sig s m n
  run : Copy.RISCV64.Call (target r.link r.initial.pc .copyPoint) n z ev
  issued : Invoked r 76 .install .install (pointResult r p a s z) z w
  call : InstallEntry r.link r.initial i j (putEntry r.link r.initial (pointResult r p a s z))
  offer : Offer i j pt keys sig (putEntry r.link r.initial (pointResult r p a s z)).mem
  kept : Intact r.initial i (putEntry r.link r.initial (pointResult r p a s z))

theorem OfferStart.advance (h : OfferStart r i j pt keys sig s m n)
    (rights : PointRights r p a i n) (run : Copy.RISCV64.Call (target r.link r.initial.pc .copyPoint) n z ev) :
    ∃ w, AtPut r p a i j pt keys sig s m n z w ev := by
  have start := h.issued.running
  have first := h.signed.kept
  have view : VirtualState (translation p a.seen a.owned) n (invoke r .copyPoint .copyPoint s) := by
    rw [rights.map]
    exact start.mapped
  obtain ⟨frame,call,offer⟩ := PointCopy.offer first.valid h.input h.signed.wait h.call h.cert view
    rights.visible rights.unique rights.grant run
  obtain ⟨_,ip,moved⟩ := h.call.leave view.regs frame.mapped.regs rights.grant run
  have room := first.valid.room
  have dst : Within (outgoingPoint i) i.layout.scratch :=
    SendMessage.offset_within (off := 1360) (n := 33) first.valid.scratch.1 (by omega) (by decide)
  have kept : Intact r.initial i (invoke r .copyPoint .copyPoint s) := first.change (plain_copy_point.invoke_mem r s)
  obtain ⟨live,next⟩ := start.after_copy kept rights.map rights.ram rights.clear dst.1 moved frame
  obtain ⟨w,issued⟩ := live.invoke 76 plain_install ip
  exact ⟨w,h,run,issued,call,offer,next.change (plain_install.invoke_mem r (pointResult r p a s z))⟩

theorem OfferStart.pair (x : OfferStart r i j pt keys sig s m n)
    (y : OfferStart d k j qt keys' sig' t m' n')
    (left : PointRights r p a i n) (right : PointRights d p b k n')
    (common : Common r d) (pub : SearchPublic i k) :
    ∃ z z' w w' ev, AtPut r p a i j pt keys sig s m n z w ev ∧
      AtPut d p b k j qt keys' sig' t m' n' z' w' ev ∧ ev.length = 233 ∧
      invokeEvents r .copyPoint s = invokeEvents d .copyPoint t ∧
      invokeEvents r .install (pointResult r p a s z) = invokeEvents d .install (pointResult d p b t z') := by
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
  refine ⟨z,z',w,w',ev,first,second,bound,plain_copy_point.events common ?_,plain_install.events common ?_⟩
  · rw [x.issued.site,y.issued.site,common.pc]
  · rw [first.issued.site,second.issued.site,common.pc]

end Discv5.OnWhoareyou.RISCV64
