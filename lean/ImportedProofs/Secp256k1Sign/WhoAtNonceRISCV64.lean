import ImportedProofs.Secp256k1Sign.WhoSendPairRISCV64
import ImportedProofs.Secp256k1Sign.WhoDeadlineRISCV64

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

structure NonceStart (r : Runtime layout ordinary) (i : Input) (idx : Fin 32)
    (keys : SessionKeys) (out : PacketEncode.Output) (s : CPU) (m n : RegisterMachine) : Prop where
  sent : AfterSend r i idx keys out s m
  issued : Invoked r 146 .copyNonce .copyNonce s m n
  call : NonceCopy r.link r.initial i idx.val (invoke r .copyNonce .copyNonce s)

theorem AfterSend.nonce (h : AfterSend r i idx keys out s m) :
    ∃ n, NonceStart r i idx keys out s m n := by
  obtain ⟨n,issued⟩ := h.live.invoke 146 plain_copy_nonce h.pc
  exact ⟨n,h,issued,(h.active.copy_nonce h.pc r.link).2.1⟩

structure NonceRights (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (idx : Fin 32) (code : Addr → Prop) (n : RegisterMachine) : Prop where
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  arch : i.layout.isa = .riscv64
  top : i.layout.childSP = frameSP r.initial
  entry : Entry (MsgFinish.RISCV64.layout p) (target r.link r.initial.pc .copyNonce) n
  visible : ∀ q, held i q ∨ i.layout.actions.Contains q → a.seen q
  clear : CopyClear p r.initial i ⟨request i idx.val + 112,12⟩
  unique : ∀ x, Reply.footprint i.layout code x → ∀ y, i.layout.stateArea.Contains y →
    p.physical x = p.physical y → x = y

theorem NonceStart.data (h : NonceStart r i idx keys out s m n)
    (rights : NonceRights r p a i idx code n) :
    Sealed i keys out (ramView p n) ∧
    QueueResult i.mem (ramView p n) i.layout i.send out.wire := by
  have live := h.issued.running
  have view : VirtualState (translation p a.seen a.owned) n (invoke r .copyNonce .copyNonce s) := by
    rw [rights.map]
    exact live.mapped
  have same (q) (hit : held i q ∨ i.layout.actions.Contains q) :
      (ramView p n).read8 q = s.mem.read8 q := by
    rw [encoder_view view (rights.visible q hit),plain_copy_nonce.invoke_mem]
  have v := h.sent.valid
  exact ⟨h.sent.sealed.keep v (fun q hit => same q (.inl hit)),
    h.sent.queue.keep v h.sent.sealed.packet ⟨v.actions.1,fun q hit => same q (.inr hit)⟩⟩

theorem NonceStart.pair (x : NonceStart r i idx keys out s m n)
    (y : NonceStart d k idx keys' out' t m' n')
    (left : NonceRights r p a i idx code n) (right : NonceRights d p b k idx code n')
    (common : Common r d) (pub : SearchPublic i k) :
    ∃ z z' ev, Call (target r.link r.initial.pc .copyNonce) n z ev ∧
      Call (target d.link d.initial.pc .copyNonce) n' z' ev ∧ ev.length = 86 ∧
      invokeEvents r .copyNonce s = invokeEvents d .copyNonce t := by
  have rhs := y.call
  rw [← common.link] at rhs
  have sp : frameSP r.initial = frameSP d.initial := by rw [frameSP,frameSP,common.stack]
  have reg := x.issued.running.mapped.regs
  have same := x.call.same rhs common.pc sp pub reg y.issued.running.mapped.regs
  have grant := right.entry
  rw [← common.pc,← common.link] at grant
  obtain ⟨z,z',ev,one,two,_,_,bound⟩ := copy_pair left.entry grant same
  rw [common.pc,common.link] at two
  change ev.length = 7 * (Copy.RISCV64.count n).toNat + 2 at bound
  rw [(x.call.args reg).2.2.1] at bound
  exact ⟨z,z',ev,one,two,bound,plain_copy_nonce.events common
    (by rw [x.sent.pc,y.sent.pc,common.pc])⟩

end Discv5.OnWhoareyou.RISCV64
