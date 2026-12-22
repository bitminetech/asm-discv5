import ImportedProofs.Secp256k1Sign.WhoJourneyFetchX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

open Discv5.PacketEncode.X86_64 (checkTrace instructionBound)
open Discv5.RequestsResend.X86_64 (Driver Boundary Allowance Event Execution)

variable {P : WirePlan} {w : WireStates}


open Discv5.Copy.X86_64 in
def CopySafe (g : Copy.X86_64.Grants) (s t : Cpu)
    (trace : List Copy.X86_64.Observation) :=
    (∀ e ∈ trace, Granted g s e) ∧
    ∀ a, ¬(destination s).Contains a → t.mem.read a = s.mem.read a

open Discv5.SendPacket.X86_64 in
def QueueSafe (g : SendPacket.X86_64.Grants) (s _t : Cpu)
    (trace : SendPacket.X86_64.Transcript) :=
    (∀ e ∈ trace.body, BodyGranted g s e) ∧ (∀ e ∈ trace.action.body, NestedActionGranted g s e) ∧
    (∀ e ∈ trace.action.child, NestedZeroGranted g s e) ∧
    (∀ e ∈ trace.endpointCopy, NestedCopyGranted g s (endpoint s) e) ∧
    (∀ e ∈ trace.copy, NestedCopyGranted g s (input s) e)

def WireStates.scanSafe (w : WireStates) (l : LinkLayout) (P : WirePlan) (i : Input) (j : Fin 32)
    (keys : SessionKeys) (code : Address → Prop) :=
  ∃ driver : Driver (forResend i).layout
      (forwarded i keys w.output) j (scanLoan i.layout code) (invokeSite l .resend w.delivery.copied),
    Boundary P.finish driver ∧ (∀ k, (driver k).bind = P.bind k) ∧
    Execution driver w.events.scan w.delivery.scanned ∧
    RequestsResend.X86_64.Protected P.finish driver w.events.scan w.delivery.scanned

def WireStates.safe (w : WireStates) (l : LinkLayout) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (code : Address → Prop)
    (t : Cpu) : Prop :=
  let text := SendMessage.encoderLoan i.layout code
  PacketEncode.Touch.Covered (encoder i j.val) i.layout.frame text
    (w.history.operands i.layout.frame (checkTrace (encoder i j.val) t (OnWhoareyou.packet i j.val pt keys sig))) ∧
  w.history.Loans (encoder i j.val) i.layout.frame text ∧
  QueueSafe P.permissions (invokeSite l .send (afterEncoding l w.encoded))
    w.delivery.queued w.events.queue ∧
  CopySafe P.copy (invokeSite l .copyNonce w.delivery.queued)
    w.delivery.copied w.events.nonce ∧
  w.scanSafe l P i j keys code

theorem Transmitted.safe (h : Transmitted l P s i j pt keys sig code t w) :
    w.safe l P i j pt keys sig code t := by
  obtain ⟨peer,tick,run⟩ := h.packet.execute
  have covered := _root_.X86_64.discv5_packet_encode.equal.memorySafety.2.2.2.2
    _ _ _ _ _ _ _ _ peer tick _ h.packet.rights _ _ run
  have d := h.delivered
  obtain ⟨driver,permit,binding,scan,_⟩ := d.run
  exact ⟨covered.1,covered.2,
    _root_.X86_64.discv5_send_packet.equal.memorySafety _ _ _ _ _ d.rights.entry d.queue.run,
    _root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ d.enter d.copied,
    driver,permit,binding,scan,
    _root_.X86_64.discv5_requests_resend.equal.memorySafety.2 _ _ _ _ _ _ driver permit _ _ scan⟩

end Discv5.OnWhoareyou.X86_64
