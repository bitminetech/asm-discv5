import ImportedProofs.Secp256k1Sign.WhoScanRestoreRISCV64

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


open Discv5.RecordChange.RISCV64 (project)
variable {idx : Fin 32} {out out' : PacketEncode.Output} {code : Addr → Prop}
attribute [local irreducible] PacketEncode.reference

open Discv5.RecordChange.RISCV64 (copy_projection)


open Discv5.Reseed.RISCV64 (projected_reg projected_read)
open Discv5.RecordChange.RISCV64 (finish_frame StackSaved WrapperReturnABI exitState)
open Discv5.RequestsResend.RISCV64 (ResultState Execution Settlement Driver Boundary)
open Discv5.LogDistance.RISCV64 (link)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

open Discv5.RequestsResend (Releases)
open Discv5.Bucket.RISCV64 (stackPointer)

theorem AtScan.pair (x : AtScan r p i idx keys out s m n z)
    (y : AtScan d p k idx keys' out' t m' n' z')
    (c : Driver p (target r.link r.initial.pc .resend) (forResend i).layout
      (forwarded i keys out) idx (scanLoan i.layout code) z)
    (e : Driver p (target r.link r.initial.pc .resend) (forResend i).layout
      (forwarded k keys' out') idx (scanLoan i.layout code) z')
    (left : Boundary c) (right : Boundary e)
    (f : ScanInput i idx keys out code) (g : ScanInput k idx keys' out' code)
    (pub : ResendPublic (forResend i) (forResend k) idx (forwarded i keys out) (forwarded k keys' out'))
    (common : Common r d) (same : i.layout = k.layout)
    (bind : ∀ j, (c j).bind = (e j).bind)
    (one : ScanReturn r p i code) (two : ScanReturn d p k code) :
    ∃ es v w, Execution c es v ∧ Execution e es w ∧ es.length ≤ 354 ∧
      Settlement c es v ∧ Settlement e es w ∧
      Sent r p i (scanLoan i.layout code) s v ∧ Sent d p k (scanLoan k.layout code) t w ∧
      wrapperObservations (scanEnd r s v) (block r.link .exit) =
        wrapperObservations (scanEnd d t w) (block d.link .exit) ∧
      Releases (forResend i).layout (scanLoan i.layout code)
        (RequestsResend.reference i.mem (forResend i).layout (forwarded i keys out) (request i idx.val))
        (RequestsResend.reference k.mem (forResend k).layout (forwarded k keys' out') (request k idx.val))
        (ramView p z) (ramView p z') (ramView p v) (ramView p w) := by
  have sp : stackPointer z = stackPointer z' := by
    rw [stackPointer,stackPointer,x.stack,y.stack,frameSP,frameSP,common.stack]
  obtain ⟨es,v,w,run,run',lim,res,res',paid,paid',scan,scan',release⟩ :=
    scan_pair (i := forResend i) (r := forResend k) c e left right
      (x.post.rebase f.space.valid) (y.post.rebase g.space.valid)
      f.space.valid g.space.valid f.counts g.counts pub sp bind
  have first := x.finish f one scan res
  rw [pub.layout,same] at res'
  rw [same] at scan'
  have second := y.finish g two scan' res'
  refine ⟨es,v,w,run,run',lim,paid,paid',first,second,?_,release⟩
  rw [common.link]
  apply Segment.public .exit d.link
  · rw [first.position,second.position,common.pc]
  · change (scanEnd r s v).reg 2 = (scanEnd d t w).reg 2
    rw [first.stack,second.stack,frameSP,frameSP,common.stack]

end Discv5.OnWhoareyou.RISCV64
