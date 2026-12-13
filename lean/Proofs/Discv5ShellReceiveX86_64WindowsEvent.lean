import Proofs.Discv5ShellReceiveX86_64WindowsSuccess

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellReceive.X86_64.Linux (zeroBytes PacketHeader)
open Discv5.ShellEndpoint.X86_64 (readEndpoint)
open Discv5.ShellNow.X86_64.Windows (Completion)

def EventImage (owner out : Cpu) : Event → Prop
  | .idle e =>
      out.mem.readSize .q (event owner).base = 24 ∧
      out.mem.readSize .q ((event owner).base + 8) = 8 ∧
      out.mem.readSize .q ((event owner).base + 16) = e.toBitVec
  | .datagram peer bytes => PacketHeader owner out peer bytes

theorem read_packet_event {owner out : Cpu} (mem : Mem) (peer : Discv5.ENREndpoint.Endpoint)
    (bytes : List UInt8) (fit : bytes.length ≤ packetCapacity)
    (endpoint : readEndpoint mem ((event owner).base + 16) = peer)
    (payload : ∀ (i : Nat) (inside : i < bytes.length),
      mem.read ((event owner).base + 56 + BitVec.ofNat 64 i) = bytes[i].toBitVec)
    (written : out.mem = zeroBytes (packetMemory mem (event owner).base (BitVec.ofNat 64 bytes.length))
      ((event owner).base + BitVec.ofNat 64 (56 + bytes.length)) (tailPadding bytes.length)) :
    EventImage owner out (.datagram peer bytes) := by
  have delivery : Discv5.ShellReceive.X86_64.Linux.PayloadBytes mem owner.regs.rdx bytes := by
    intro i inside
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact payload i inside
  exact Discv5.ShellReceive.X86_64.Linux.read_packet_image owner out mem peer bytes fit delivery endpoint written

theorem execute_receive_event {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first pollRegisters : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) :
    ∃ pollArgs call, pollArgs.arguments socket (firstInterval deadline first) ∧
      (∃ pre, Replay g api owner socket owner none pre
      [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters] call none ∧ call.rip = api.receive) ∧
      ∀ (registers : Completion) (c : ReceiveCompletion socket) (d : Datagram),
        c.reply = .transferred d → receiveSenderValid call c →
        ∃ out trace,
          Replay g api owner socket owner none trace
            [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters,
              .receive (receiveCall call) c registers] out none ∧
          (receiveCall call).arguments socket ∧ trace.length ≤ 120 ∧ Returned owner out ∧
          EventImage owner out (received .windows ⟨socket, packetCapacity, senderCapacity⟩ c.reply) := by
  obtain ⟨pollArgs, call, args, prefixProof, run⟩ := execute_receive_success entry first pollRegisters flags nonzero
  refine ⟨pollArgs, call, args, prefixProof, ?_⟩
  intro registers c d transferred sender
  obtain ⟨out, trace, endpoint, replay, recvArgs, bound, returned, peer, _, data, eventResult⟩ :=
    run registers c d transferred sender
  have cap : d.bytes.length ≤ packetCapacity := by
    have fit := c.valid
    rw [transferred] at fit
    exact fit rfl
  refine ⟨out, trace, replay, recvArgs, bound, returned, ?_⟩
  rw [transferred]
  simp only [received, List.take_of_length_le cap]
  by_cases rejected : (Discv5.ShellEndpoint.reference d.sender).1 = 0
  · rw [if_pos rejected]
    have idle := (if_pos rejected) ▸ eventResult
    exact idle.2
  · rw [if_neg rejected]
    have written := (if_neg rejected) ▸ eventResult
    exact read_packet_event endpoint _ d.bytes cap peer data written

end Discv5.ShellReceive.X86_64.Windows
