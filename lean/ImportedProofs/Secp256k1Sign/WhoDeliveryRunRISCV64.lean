import ImportedProofs.Secp256k1Sign.WhoScanFinishRISCV64
import ImportedProofs.Secp256k1Sign.WhoDeliveryInput

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendPacket.RISCV64 (Transcript Completed)
open Discv5.RequestsResend.RISCV64 (Driver Boundary Execution Settlement Event)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

structure DeliveryStates where
  entered : RegisterMachine
  queued : RegisterMachine
  nonce : RegisterMachine
  copied : RegisterMachine
  resend : RegisterMachine
  scanned : RegisterMachine

structure DeliveryTrace where
  queue : Transcript
  nonce : List Copy.RISCV64.Access
  scan : List Event

def sendCPU (r : Runtime layout ordinary) (s : CPU) :=
  invoke r .send .send (encodedTest.step s)

noncomputable def queueCPU (r : Runtime layout ordinary) (s : CPU) (x : RegisterMachine) :=
  projection layout x (sendCPU r s)

noncomputable def stampCPU (r : Runtime layout ordinary) (s : CPU) (x y : RegisterMachine) :=
  projection layout y (invoke r .copyNonce .copyNonce (queueCPU r s x))

noncomputable def DeliveryStates.observations (x : DeliveryStates) (r : Runtime layout ordinary) (s : CPU) :=
  let u := stampCPU r s x.queued x.copied
  (invokeEvents r .send (encodedTest.step s),invokeEvents r .copyNonce (queueCPU r s x.queued),
    invokeEvents r .resend u,wrapperObservations (scanEnd r u x.scanned) (block r.link .exit))

structure QueuePath (r : Runtime layout ordinary) (p : Placement) (a : PartySpace) (actual : Nat)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (out : PacketEncode.Output) (s : CPU) (n z x y : RegisterMachine) (tr : Transcript) : Prop where
  issued : Invoked r 143 .send .send (encodedTest.step s) n z
  start : SendStart r p a actual i j pt keys sig out (sendCPU r s) z
  run : Completed (target r.link r.initial.pc .send) z x tr
  after : AfterSend r i j keys out (queueCPU r s x) x
  next : NonceStart r i j keys out (queueCPU r s x) x y

def ScanHost (p : Placement) (base : Addr) (bind : Fin 32 → SendMessage.RISCV64.Binding)
    (frame : SendMessage.Layout) (send : SendMessage.Input) (j : Fin 32) (loan : Addr → Prop)
    (z : RegisterMachine) :=
  ∃ driver : Driver p base frame send j loan z, Boundary driver ∧ ∀ a, (driver a).bind = bind a

structure DeliveryAccess (r : Runtime layout ordinary) (p : Placement) (a b : PartySpace)
    (actual : Nat) (bind : Fin 32 → SendMessage.RISCV64.Binding)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (n : RegisterMachine) : Prop where
  ret : ScanReturn r p i code
  send : ∀ z, Invoked r 143 .send .send (encodedTest.step s) n z → SendRights r p a actual i z
  copy : ∀ {out z x y tr}, QueuePath r p a actual i j pt keys sig out s n z x y tr →
    NonceRights r p b i j code y
  stamp : ∀ {out z x y tr u xs}, QueuePath r p a actual i j pt keys sig out s n z x y tr →
    Copy.RISCV64.Call (target r.link r.initial.pc .copyNonce) y u xs →
    ∀ op ∈ Segment.resend.operands (stampCPU r s x u), op.permitted (stampCPU r s x u).mem = true
  scan : ∀ {out z x y tr u xs w}, QueuePath r p a actual i j pt keys sig out s n z x y tr →
    Copy.RISCV64.Call (target r.link r.initial.pc .copyNonce) y u xs →
    AtScan r p i j keys out (stampCPU r s x u) y u w →
    ScanHost p (target r.link r.initial.pc .resend) bind (forResend i).layout
      (forwarded i keys out) j (scanLoan i.layout code) w

structure DeliveryRun (r : Runtime layout ordinary) (p : Placement) (a b : PartySpace)
    (actual : Nat) (bind : Fin 32 → SendMessage.RISCV64.Binding)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (out : PacketEncode.Output) (code : Addr → Prop) (s : CPU) (n : RegisterMachine)
    (x : DeliveryStates) (tr : DeliveryTrace) : Prop where
  queue : QueuePath r p a actual i j pt keys sig out s n x.entered x.queued x.nonce tr.queue
  rights : NonceRights r p b i j code x.nonce
  copied : Copy.RISCV64.Call (target r.link r.initial.pc .copyNonce) x.nonce x.copied tr.nonce
  scan : AtScan r p i j keys out (stampCPU r s x.queued x.copied) x.nonce x.copied x.resend
  run : ∃ driver : Driver p (target r.link r.initial.pc .resend) (forResend i).layout
      (forwarded i keys out) j (scanLoan i.layout code) x.resend,
      Boundary driver ∧ (∀ k, (driver k).bind = bind k) ∧
      Execution driver tr.scan x.scanned ∧ Settlement driver tr.scan x.scanned
  result : Sent r p i (scanLoan i.layout code) (stampCPU r s x.queued x.copied) x.scanned

end Discv5.OnWhoareyou.RISCV64
