import ImportedProofs.Secp256k1Sign.WhoJourneyFetchRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (checkTrace instructionBound)
open Discv5.RequestsResend.RISCV64 (Driver Boundary Allowance Event Execution)

variable {P : WirePlan} {w : WireStates}


open Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 in
def CopySafe (layout : Copy.RISCV64.Placement) (base : Addr) (s t : RegisterMachine)
    (trace : List Copy.RISCV64.Access) :=
    (∀ event ∈ trace, ∀ g ∈ event.granules, Span (codeRegion base) g.1 g.2 ∧
      ∀ j, j < g.2 → layout.executable (g.1 + BitVec.ofNat 64 j)) ∧
    (∀ addr ∈ trace.filterMap Access.read, (input s).Contains addr ∧ layout.readable addr) ∧
    (∀ addr ∈ trace.filterMap Access.write, (output s).Contains addr ∧ layout.writable addr) ∧
    (∀ physical, ¬outputBacking layout s physical → t.mem[physical]? = s.mem[physical]?) ∧
    RAMFrame layout.ordinary s t

open Discv5.SendPacket.RISCV64 in
def QueueSafe (p : Placement) (base : Addr) (s t : RegisterMachine)
    (trace : SendPacket.RISCV64.Transcript) :=
    TraceGrants p s base trace ∧ RAMFrame p.ordinary s t ∧ Unwritten p s t

def WireStates.scanSafe (w : WireStates) (r : Runtime layout ordinary) (P : WirePlan) (i : Input) (j : Fin 32)
    (keys : SessionKeys) (code : Addr → Prop) :=
  ∃ driver : Driver P.place (target r.link r.initial.pc .resend) (forResend i).layout
      (forwarded i keys w.output) j (scanLoan i.layout code) w.delivery.resend,
    Boundary driver ∧ (∀ k, (driver k).bind = P.bind k) ∧
    Execution driver w.events.scan w.delivery.scanned ∧
    RequestsResend.RISCV64.Protected driver w.events.scan w.delivery.scanned

def WireStates.safe (w : WireStates) (r : Runtime layout ordinary) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (code : Addr → Prop)
    (n : RegisterMachine) : Prop :=
  let text := SendMessage.encoderLoan i.layout code
  PacketEncode.Touch.Covered (encoder i j.val) i.layout.frame text
    (w.history.operands (checkTrace P.linked P.place (target r.link r.initial.pc .encode) (encoder i j.val) n (OnWhoareyou.packet i j.val pt keys sig))) ∧
  w.history.Loans (encoder i j.val) i.layout.frame text ∧
  QueueSafe P.place (target r.link r.initial.pc .send) w.delivery.entered
    w.delivery.queued w.events.queue ∧
  CopySafe (MsgFinish.RISCV64.layout P.place) (target r.link r.initial.pc .copyNonce) w.delivery.nonce
    w.delivery.copied w.events.nonce ∧
  w.scanSafe r P i j keys code

theorem Transmitted.safe (h : Transmitted r P i j pt keys sig code s m n w) :
    w.safe r P i j pt keys sig code n := by
  obtain ⟨peer,tick,run⟩ := h.packet.execute
  have covered := _root_.RISCV64.discv5_packet_encode.equal.memorySafety.2.2
    _ _ _ _ _ _ _ peer tick _ h.packet.rights.entry _ _ run
  have d := h.delivered
  obtain ⟨driver,permit,binding,scan,_⟩ := d.run
  exact ⟨covered.1,covered.2,
    _root_.RISCV64.discv5_send_packet.equal.memorySafety _ _ _ _ _ _ d.queue.start.rights.entry d.queue.run,
    _root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ d.rights.entry d.copied,
    driver,permit,binding,scan,
    _root_.RISCV64.discv5_requests_resend.equal.memorySafety.2 _ _ _ _ _ _ _ driver permit _ _ scan⟩

end Discv5.OnWhoareyou.RISCV64
