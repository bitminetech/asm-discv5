import ImportedProofs.Secp256k1Sign.WhoNonceKeepRISCV64
import ImportedProofs.Secp256k1Sign.WhoScanRISCV64
import ImportedProofs.Secp256k1Sign.WhoScanInput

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
open Discv5.Copy.RISCV64 (Entry Call)

structure AtScan (r : Runtime layout ordinary) (p : Placement) (i : Input) (idx : Fin 32)
    (keys : SessionKeys) (out : PacketEncode.Output) (s : CPU) (m n z : RegisterMachine) : Prop where
  active : Sending r.initial i idx.val s
  issued : Invoked r 150 .resend .resend s n z
  call : ResendCall r.link r.initial i idx.val (invoke r .resend .resend s)
  sealed : Sealed i keys out (ramView p m)
  post : Posted i idx keys out (ramView p m) (ramView p z)
  saved : SavedBytes r.initial (invoke r .resend .resend s)

theorem NonceStart.advance (h : NonceStart r i idx keys out s m n)
    (g : RequestDispatch.Space i.layout i.send code)
    (input : i.Valid) (pending : waiting i = some idx.val) (counts : RequestsResend.Counts i.layout i.mem)
    (rights : NonceRights r p a i idx code n)
    (run : Call (target r.link r.initial.pc .copyNonce) n z ev)
    (access : let t := projection layout z (invoke r .copyNonce .copyNonce s)
      ∀ x ∈ Segment.resend.operands t, x.permitted t.mem = true) :
    ∃ w, AtScan r p i idx keys out (projection layout z (invoke r .copyNonce .copyNonce s)) n z w := by
  let u := invoke r .copyNonce .copyNonce s
  let t := projection layout z u
  obtain ⟨live,active,ip,saved⟩ := h.after_copy g rights run
  have start : VirtualState (translation p a.seen a.owned) n u := by
    rw [rights.map]
    exact h.issued.running.mapped
  have stop : VirtualState (translation p a.seen a.owned) z t := by
    rw [rights.map]
    exact live.mapped
  obtain ⟨data,queue⟩ := h.data rights
  obtain ⟨_,pos,call,post⟩ := h.call.post g input pending counts data queue start stop rights.visible
    rights.unique rights.entry run
  obtain ⟨v,path,next⟩ := live.block 150 .resend ip access
  obtain ⟨w,branch,ready⟩ := next.call 157 .resend pos
  have after : VirtualState (translation p a.seen a.owned) w (invoke r .resend .resend t) := by
    rw [rights.map]
    exact ready.mapped
  have mem : (invoke r .resend .resend t).mem = stamped i idx.val t.mem :=
    (active.resend ip r.link).2.2
  exact ⟨w,active,⟨rfl,ip,⟨v,path,branch⟩,ready⟩,call,data,
    post.keep g.valid input pending counts (fun q hit => after.ram q (rights.visible q hit)),
    saved.stamp g.valid rights.arch rights.top mem⟩

theorem AtScan.events (x : AtScan r p i idx keys out s m n z)
    (y : AtScan d p k idx keys' out' t m' n' z')
    (common : Common r d) (pub : SearchPublic i k) :
    invokeEvents r .resend s = invokeEvents d .resend t := by
  have pc : s.pc = t.pc := by rw [x.issued.site,y.issued.site,common.pc]
  have dst : request i idx.val = request k idx.val := by
    unfold request RequestDispatch.record SendMessage.Layout.atOffset SendMessage.Layout.stateArea
    rw [pub.state]
  have eq := Segment.public .resend d.link pc
    ⟨x.active.slot.trans (dst.trans y.active.slot.symm),
      x.active.work.trans (pub.context.trans y.active.work.symm)⟩
  change wrapperObservations s (block d.link (.args .resend)) =
    wrapperObservations t (block d.link (.args .resend)) at eq
  rw [invokeEvents,invokeEvents,common.link,common.pc,eq]

end Discv5.OnWhoareyou.RISCV64
