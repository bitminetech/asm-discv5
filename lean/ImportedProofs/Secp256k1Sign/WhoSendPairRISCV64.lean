import ImportedProofs.Secp256k1Sign.WhoSendKeepRISCV64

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


open Discv5.SendPacket.RISCV64 (Entry Completed Transcript privatePhysical OwnsPhysical execution_facts)
open Discv5.RecordChange.RISCV64 (project)
variable {idx : Fin 32} {out out' : PacketEncode.Output} {actual : Nat} {tr : Transcript}
attribute [local irreducible] PacketEncode.reference

theorem AtSend.issue (h : AtSend r i idx.val pt keys sig s m n)
    (input : i.Valid) (pending : waiting i = some idx.val)
    (permit : ∀ z, Invoked r 143 .send .send (encodedTest.step s) n z → SendRights r p a actual i z) :
    ∃ z out, Invoked r 143 .send .send (encodedTest.step s) n z ∧
      SendStart r p a actual i idx pt keys sig out (invoke r .send .send (encodedTest.step s)) z := by
  obtain ⟨z,issued⟩ := h.live.invoke 143 plain_send h.pc
  have rights := permit z issued
  let u := invoke r .send .send (encodedTest.step s)
  have view : VirtualState (translation p a.seen a.owned) z u := by
    rw [rights.map]
    exact issued.running.mapped
  have mem : u.mem = (encodedTest.step s).mem := plain_send.invoke_mem r _
  have kept : Intact r.initial i u := h.kept.change mem
  obtain ⟨out,ref,data⟩ := h.sealed
  refine ⟨z,out,issued,issued.running,(h.active.send h.pc r.link).2.1,kept,input,pending,rights,ref,?_,?_⟩
  · apply data.keep kept.valid
    intro q hit
    rw [encoder_view view (rights.visible q (.inl hit)),mem]
  · apply kept.queue.trans
    exact ⟨kept.valid.actions.1,fun q hit => encoder_view view (rights.visible q (.inr hit))⟩

theorem AtSend.events (x : AtSend r i idx.val pt keys sig s m n)
    (y : AtSend d k idx.val qt keys' sig' t m' n') (same : Common r d) :
    invokeEvents r .send (encodedTest.step s) = invokeEvents d .send (encodedTest.step t) :=
  plain_send.events same (by rw [x.pc,y.pc,same.pc])

structure AfterSend (r : Runtime layout ordinary) (i : Input) (idx : Fin 32)
    (keys : SessionKeys) (out : PacketEncode.Output) (s : CPU) (m : RegisterMachine) : Prop where
  live : Running r m s
  active : Sending r.initial i idx.val s
  pc : s.pc = r.initial.pc + 470
  valid : i.layout.Valid i.send
  sealed : Sealed i keys out s.mem
  queue : QueueResult i.mem s.mem i.layout i.send out.wire
  saved : ∀ q, savedAt r.initial q → s.mem.read8 q = (RecordChange.RISCV64.openedState r.initial).mem.read8 q

theorem SendStart.advance (h : SendStart r p a actual i idx pt keys sig out s m)
    (run : Completed (target r.link r.initial.pc .send) m n tr)
    (effect : SendPacket.RISCV64.Result p m n i.send.destination i.send.padding out.wire) :
    AfterSend r i idx keys out (projection layout n s) n := by
  have rights := h.rights
  have proj := send_projection h.live.mapped rights.entry run
  have stop : VirtualState (translation p a.seen a.owned) n (projection layout n s) := by
    rw [rights.map]
    exact proj.mapped
  have valid := h.kept.valid
  obtain ⟨active,ip,data,queue⟩ := h.call.leave valid h.args h.data h.queue h.view.regs stop.regs
    rights.apart rights.distinct rights.entry run effect
  rw [rights.ram] at proj
  refine ⟨h.live.resume proj ?_,active,ip,valid,data.keep valid ?_,queue.keep valid data.packet ?_,
    fun x hit => (h.frame run x (.inl hit)).trans (h.kept.saved x hit)⟩
  · intro x exec
    rw [← h.live.permission] at exec
    exact h.frame run x (.inr exec)
  · exact fun q hit => (encoder_view stop (rights.visible q (.inl hit))).symm
  · exact ⟨valid.actions.1,fun q hit => (encoder_view stop (rights.visible q (.inr hit))).symm⟩

theorem SendStart.pair (x : SendStart r p a actual i idx pt keys sig out s m)
    (y : SendStart d p b actual k idx qt keys' sig' out' t m')
    (common : Common r d) (pub : SendPublic i k idx.val) :
    ∃ n n' tr, Completed (target r.link r.initial.pc .send) m n tr ∧
      Completed (target d.link d.initial.pc .send) m' n' tr ∧
      AfterSend r i idx keys out (projection layout n s) n ∧
      AfterSend d k idx keys' out' (projection other n' t) n' ∧ tr.length ≤ 18000 := by
  have rhs := y.call
  rw [← common.link] at rhs
  have sp : frameSP r.initial = frameSP d.initial := by rw [frameSP,frameSP,common.stack]
  have same := x.call.same rhs x.args y.args x.input y.input x.pending y.pending x.reference y.reference
    common.pc sp pub x.view.regs y.view.regs
  have grant := y.rights.entry
  rw [← common.link,← common.pc] at grant
  have args := y.args
  rw [← pub.layout] at args
  obtain ⟨n,n',tr,one,two,bound,a1,b1⟩ := send_pair x.args args x.rights.entry grant same
  rw [common.pc,common.link] at two
  exact ⟨n,n',tr,one,two,x.advance one a1,y.advance two b1,bound⟩

end Discv5.OnWhoareyou.RISCV64
