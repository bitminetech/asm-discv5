import ImportedProofs.Discv5PacketDecode.X86_64.AuthDispatchStage

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.HMACSHA256 (regionSlice_inside)
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

structure FixedAuthReady (p : Program) (initial out : Cpu) (packet : ByteList) : Prop where
  live : out.ms = none
  direction : out.flags.df = false
  stack : out.regs.get .rsp = privateStack initial
  header : out.regs.get .r12 = initial.regs.rdx
  auth : out.regs.get .r15 = plaintextBase initial + 23#64
  images : Images p out

theorem AuthReady.toFixedAuthReady {p : Program} {initial out : Cpu} {packet : ByteList} {node : NodeId}
    {iv : Block} (ready : AuthReady p initial out packet node iv) :
    FixedAuthReady p initial out packet :=
  ⟨ready.live, ready.direction, ready.stack, ready.header, ready.auth, ready.images⟩

theorem Entry.fixed_auth_scheduled {p : Program} {a : Authority} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (c : Callee) (target : c.target p = p.copy)
    {dst dw src sw n : Nat} (width : src = 0 → sw = 3)
    (callPC : s.rip + (BitVec.ofNat 64 dw + BitVec.ofNat 64 sw + 5#64) = c.pc p)
    (ready : FixedAuthReady p initial s packet)
    (sourceFits : 23 + src + n ≤ 496) (destinationFits : dst + n ≤ 1064)
    {bytes : List UInt8} (length : bytes.length = n)
    (sourceBytes : Bytes s.mem (plaintextBase initial + BitVec.ofNat 64 (23 + src)) bytes)
    {trace : List Event}
    (setup : Replay p.wrapper p.calls a s trace (runLinear (authCopyArgs dst dw src sw (BitVec.ofNat 64 n)) s))
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) :
    ∃ localTrace child events out, Schedule p.wrapper p.calls a peer tick s localTrace child ∧
      CopySchedule.Scheduled p.copy (p.wrapper + BitVec.ofNat 64 (c.site + 5)) peer
        (tick + localTrace.length) child events out ∧ events.length = n + 4 ∧
      FixedAuthReady p initial out packet ∧ out.rip = p.wrapper + BitVec.ofNat 64 (c.site + 5) ∧
      Bytes out.mem (initial.regs.rdx + BitVec.ofNat 64 dst) bytes ∧
      (∀ x, (p.scope initial packet.size).protected x → ¬(headerSlice initial dst n).Contains x →
        ¬(childSlot initial).Contains x → out.mem.read x = s.mem.read x) ∧
      localTrace = trace ++ [callEvent p c (privateStack initial)] ∧
      events = authCopyEvents p initial dst src n := by
  obtain ⟨before, serial, events, localTrace, call, loan, copied, ticks, result, setupMem, header, auth, df, exactLocal, exactCopy⟩ :=
    entry.fixed_auth_copy c target width callPC ready.live ready.direction ready.images ready.stack ready.header
      ready.auth sourceFits destinationFits length sourceBytes setup
  obtain ⟨childMem, memory, parent, child, held⟩ :=
    entry.schedule_header_copy_from call loan copied result.pc peer tick s.mem (fun _ _ => rfl)
  have data := bytes_agree (r := headerRegion initial) entry.headerPlaced (fun x h => held x (.inr (.inl h))) dst
    (length.symm ▸ destinationFits) result.data
  exact ⟨localTrace, _, events, _, parent, child, ticks,
    ⟨result.live, df, result.stack, header, auth, entry.images_frame result.images (fun x h => held x (.inl h))⟩,
    result.pc, data, fun x h off slot => (held x h).trans
      ((result.frame x (length.symm ▸ off) slot).trans (congrArg (fun m : Mem => m.read x) setupMem)),
    exactLocal, exactCopy⟩

theorem auth_bytes_length (packet : ByteList) (node : NodeId) (iv : Block)
    (passed : ¬badEnvelope (clearFlag packet node iv) packet.bytes.size (authSize (clearBytes packet node iv))) :
    ((clearBytes packet node iv).drop 23 |>.take (authSize (clearBytes packet node iv))).length =
      authSize (clearBytes packet node iv) := by
  have enough : 23 + authSize (clearBytes packet node iv) ≤ (clearBytes packet node iv).length := by
    unfold badEnvelope at passed
    rw [clear_bytes_length, Nat.le_min]
    omega
  rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]

end Discv5.PacketDecode.X86_64
