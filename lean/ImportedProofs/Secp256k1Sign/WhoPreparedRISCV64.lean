import ImportedProofs.Secp256k1Sign.WhoPartRunRISCV64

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

variable {w v y w' v' y' : RegisterMachine} {ev' : List Copy.RISCV64.Access}

structure IdentityAccess (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (j : Nat) (s : CPU) (m : RegisterMachine) : Prop where
  first : ∀ {n}, AtID r i j .initiator s m n → PartyRights r p a i .initiator n
  further : ∀ {n z w ev}, IDDone r p a i j .initiator s m n z ev →
    AtID r i j .recipient (idResult r p a .initiator s z) z w → PartyRights r p a i .recipient w

noncomputable def both (r : Runtime layout ordinary) (p : Placement) (a : PartySpace) (s : CPU)
    (z v : RegisterMachine) := idResult r p a .recipient (idResult r p a .initiator s z) v

structure AtDerive (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (j : Nat) (pt : Vector UInt8 33) (s : CPU)
    (m n z w v y : RegisterMachine) (ev ev' : List Copy.RISCV64.Access) : Prop where
  accepted : Accepted r i j pt m s
  first : IDDone r p a i j .initiator s m n z ev
  second : IDDone r p a i j .recipient (idResult r p a .initiator s z) z w v ev'
  issued : Invoked r 47 .derive .derive (both r p a s z v) v y
  call : DeriveCall r.link r.initial i j (deriveEntry r.link r.initial (both r p a s z v))
  bytes : Prepared i j pt (deriveEntry r.link r.initial (both r p a s z v)).mem
  kept : Intact r.initial i (deriveEntry r.link r.initial (both r p a s z v))

theorem Accepted.derive (h : Accepted r i j pt m s)
    (first : IDDone r p a i j .initiator s m n z ev)
    (second : IDDone r p a i j .recipient (idResult r p a .initiator s z) z w v ev') :
    ∃ y, AtDerive r p a i j pt s m n z w v y ev ev' := by
  obtain ⟨y,entry⟩ := second.live.invoke 47 plain_derive second.copied.pc
  obtain ⟨call,data⟩ := IdentityRun.parties h.active h.pos first.copied second.copied
    rfl rfl h.valid h.wait h.inputs h.used
  obtain ⟨_,_,mem⟩ := second.copied.next.derive second.copied.pc r.link
  exact ⟨y,h,first,second,entry,call,data,second.kept.change mem⟩

noncomputable def identityEvents (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (s : CPU) (z v : RegisterMachine) :=
  invokeEvents r .copyLocal s ++ invokeEvents r .copyRemote (idResult r p a .initiator s z) ++
    invokeEvents r .derive (both r p a s z v)

theorem Accepted.pair (x : Accepted r i j pt m s) (y : Accepted d k j qt m' t)
    (left : IdentityAccess r p a i j s m) (right : IdentityAccess d p b k j t m')
    (common : Common r d) (pub : SearchPublic i k) :
    ∃ n z w v y n' z' w' v' y' ev ev', AtDerive r p a i j pt s m n z w v y ev ev' ∧
      AtDerive d p b k j qt t m' n' z' w' v' y' ev ev' ∧ ev.length = 226 ∧ ev'.length = 226 ∧
      identityEvents r p a s z v = identityEvents d p b t z' v' := by
  obtain ⟨n,one⟩ := x.first
  obtain ⟨n',two⟩ := y.first
  obtain ⟨z,z',ev,c,e,lo,l⟩ := one.pair two (left.first one) (right.first two) common pub
  obtain ⟨w,first⟩ := c.next
  obtain ⟨w',second⟩ := e.next
  obtain ⟨v,v',ev',g,h,hi,f⟩ :=
    first.pair second (left.further c first) (right.further e second) common pub
  obtain ⟨u,a1⟩ := x.derive c g
  obtain ⟨u',a2⟩ := y.derive e h
  have ip : (both r p a s z v).pc = (both d p b t z' v').pc :=
    g.copied.pc.trans ((congrArg (· + BitVec.ofNat 64 (callOffset Party.recipient.edge + 4))
      common.pc).trans h.copied.pc.symm)
  refine ⟨n,z,w,v,u,n',z',w',v',u',ev,ev',a1,a2,lo,hi,?_⟩
  exact congrArg₂ List.append (congrArg₂ List.append l f) (plain_derive.events common ip)

end Discv5.OnWhoareyou.RISCV64
