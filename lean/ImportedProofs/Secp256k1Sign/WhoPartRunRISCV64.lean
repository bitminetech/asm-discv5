import ImportedProofs.Secp256k1Sign.WhoKeptRISCV64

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

def idPart : Party → Segment
  | .initiator => .copyLocal
  | .recipient => .copyRemote

def idTick : Party → Nat
  | .initiator => 38
  | .recipient => 44

theorem id_plain (side : Party) : PlainArgs (idPart side) side.edge := by
  cases side
  · exact plain_copy_local
  · exact plain_copy_remote

theorem invoke_id (r : Runtime layout ordinary) (side : Party) (s : CPU) :
    invoke r (idPart side) side.edge s = idEntry r.link r.initial side s := by
  cases side <;> rfl

structure PartyRights (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (side : Party) (n : RegisterMachine) : Prop where
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  grant : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (target r.link r.initial.pc side.edge) n
  visible : ∀ x, held i x → a.seen x
  unique : ∀ x, held i x → ∀ y, (side.dst i).Contains y → p.physical x = p.physical y → x = y
  kept : PartyFrame p a r.initial i side

structure AtID (r : Runtime layout ordinary) (i : Input) (j : Nat)
    (side : Party) (s : CPU) (m n : RegisterMachine) : Prop where
  issued : Invoked r (idTick side) (idPart side) side.edge s m n
  call : PartyCall r.link r.initial i j side (idEntry r.link r.initial side s)
  live : Running r n (idEntry r.link r.initial side s)
  matched : waiting i = some j
  kept : Intact r.initial i (idEntry r.link r.initial side s)

theorem Running.party (h : Running r m s) (side : Party) (kept : Intact r.initial i s)
    (matched : waiting i = some j)
    (ip : s.pc = r.initial.pc + BitVec.ofNat 64 (offset (idPart side).part))
    (call : PartyCall r.link r.initial i j side (idEntry r.link r.initial side s)) :
    ∃ n, AtID r i j side s m n := by
  obtain ⟨n,start⟩ := h.invoke (idTick side) (id_plain side) ip
  have live := start.running
  rw [invoke_id] at live
  refine ⟨n,start,call,live,matched,kept.change ?_⟩
  rw [← invoke_id]
  exact (id_plain side).memory s

theorem Accepted.first (h : Accepted r i j pt m s) : ∃ n, AtID r i j .initiator s m n :=
  h.running.party .initiator h.intact h.wait h.pos (h.active.local_id h.pos r.link).2.1

theorem AtID.start (h : AtID r i j side s m n) (rights : PartyRights r p a i side n) :
    IdentityStart p a r.link r.initial i j side (idEntry r.link r.initial side s) n := by
  refine ⟨h.call,loan h.kept.valid h.matched,?_,rights.grant,rights.visible,rights.unique⟩
  rw [rights.map]
  exact h.live.mapped

noncomputable def idResult (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (side : Party) (s : CPU) (z : RegisterMachine) :=
  afterID p a (idEntry r.link r.initial side s) z

structure IDDone (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (j : Nat) (side : Party) (s : CPU) (m n z : RegisterMachine)
    (ev : List Copy.RISCV64.Access) : Prop where
  start : AtID r i j side s m n
  copied : IdentityRun p a r.link r.initial i j side (idEntry r.link r.initial side s) n z ev
  live : Running r z (idResult r p a side s z)
  kept : Intact r.initial i (idResult r p a side s z)

theorem AtID.done (h : AtID r i j side s m n) (rights : PartyRights r p a i side n)
    (run : IdentityRun p a r.link r.initial i j side (idEntry r.link r.initial side s) n z ev) :
    IDDone r p a i j side s m n z ev :=
  ⟨h,run,run.resume rights.kept h.live rights.map rights.ram,run.intact rights.kept h.kept⟩

theorem AtID.pair (x : AtID r i j side s m n) (y : AtID d k j side t m' n')
    (left : PartyRights r p a i side n) (right : PartyRights d p b k side n')
    (common : Common r d) (pub : SearchPublic i k) :
    ∃ z z' ev, IDDone r p a i j side s m n z ev ∧ IDDone d p b k j side t m' n' z' ev ∧
      ev.length = 226 ∧ invokeEvents r side.edge s = invokeEvents d side.edge t := by
  have rhs := y.start right
  generalize hx : idEntry d.link d.initial side t = cpu at rhs
  rw [← common.link] at rhs
  have sp : frameSP r.initial = frameSP d.initial := by rw [frameSP,frameSP,common.stack]
  obtain ⟨z,z',ev,one,two,bound⟩ := (x.start left).pair rhs common.pc sp pub
  rw [common.link,← hx] at two
  have ip := x.issued.site.trans ((congrArg (· + BitVec.ofNat 64 (offset (idPart side).part))
    common.pc).trans y.issued.site.symm)
  exact ⟨z,z',ev,x.done left one,y.done right two,bound,(id_plain side).events common ip⟩

theorem IDDone.next (h : IDDone r p a i j .initiator s m n z ev) :
    ∃ w, AtID r i j .recipient (idResult r p a .initiator s z) z w :=
  h.live.party .recipient h.kept h.start.matched h.copied.pc
    (h.copied.next.remote_id h.copied.pc h.copied.cursor r.link).2.1

end Discv5.OnWhoareyou.RISCV64
