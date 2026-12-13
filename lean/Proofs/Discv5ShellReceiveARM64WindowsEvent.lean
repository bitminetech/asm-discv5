import Proofs.Discv5ShellReceiveARM64WindowsSuccess
import Proofs.Discv5ShellReceiveARM64LinuxEvent

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.Bucket.ARM64 (read64_write64 write64_outside)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.ShellReceive.WindowsWait (roundedPacket roundedPacket_toNat)
open Discv5.ShellEndpoint.ARM64 (readEndpoint)
open Discv5.ShellNow.ARM64.System (Completion)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def EventImage (owner out : State) (result : Event) : Prop :=
  let base := (event owner).base
  out.mem.read64 base = BitVec.ofNat 64 result.size ∧
    out.mem.read64 (base + 8) = result.kind.toBitVec ∧
    match result with
    | .idle e => out.mem.read64 (base + 16) = e.toBitVec
    | .datagram peer bytes =>
      readEndpoint out.mem (base + 16) = peer ∧
      out.mem.read64 (base + 48) = BitVec.ofNat 64 bytes.length ∧
      (∀ i : Fin bytes.length, out.mem.read8 (base + BitVec.ofNat 64 (56 + i.val)) = bytes[i].toBitVec) ∧
      ∀ i < tailPadding bytes.length, out.mem.read8 (base + BitVec.ofNat 64 (56 + bytes.length + i)) = 0

private theorem offsets_apart (base : Address) (off k j : Nat)
    (fit : off < 2^64) (width : k+j < 2^64) (different : off ≠ k+j) :
    base + BitVec.ofNat 64 off ≠ base + BitVec.ofNat 64 k + BitVec.ofNat 64 j := by
  intro eq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  have indices := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit, Nat.mod_eq_of_lt width] at indices
  exact different indices

private theorem padded_zero (m : Memory) (base : Address) (n i : Nat) (small : n ≤ 7) (inside : i < n) :
    (zeroBytes m base n).read8 (base + BitVec.ofNat 64 i) = 0 := by
  induction n generalizing m base i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [BitVec.add_zero]
      change (zeroBytes (m.write8 base 0) (base + 1) n).read8 base = _
      have apart : ¬Within (base + 1) n base := by
        rintro ⟨j, fit, eq⟩
        exact offsets_apart base 0 1 j (by decide) (by omega) (by omega) (by
          simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eq)
      unfold Memory.read8
      rw [zero_keeps _ _ _ _ apart]
      simp [Memory.write8]
    | succ i =>
      change (zeroBytes (m.write8 base 0) (base + 1) n).read8 (base + BitVec.ofNat 64 (i+1)) = _
      have address : base + BitVec.ofNat 64 (i+1) = (base + 1) + BitVec.ofNat 64 i := by
        rw [Nat.add_comm i 1, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      rw [address]
      exact ih _ _ i (by omega) (by omega)

private theorem packet_words (m : Memory) (base n : Address) :
    let header := packetMemory m base n
    header.read64 base = roundedPacket n ∧ header.read64 (base + 8) = 1 ∧
      header.read64 (base + 48) = n ∧
      readEndpoint header (base + 16) = readEndpoint m (base + 16) := by
  let length := m.write64 (base + 48) n
  let size := length.write64 base (roundedPacket n)
  let header := size.write64 (base + 8) 1
  open Discv5.ShellReceive.ARM64.Linux (event_words_disjoint) in
  have tagKeeps (off : Nat) (fit : off + 8 ≤ 56) (separate : off + 8 ≤ 8 ∨ 16 ≤ off) :
      header.read64 (base + BitVec.ofNat 64 off) = size.read64 (base + BitVec.ofNat 64 off) :=
    event_words_disjoint size base 1 off 8 fit (by decide) separate
  open Discv5.ShellReceive.ARM64.Linux (event_words_disjoint) in
  have sizeKeeps (off : Nat) (fit : off + 8 ≤ 56) (separate : 8 ≤ off) :
      size.read64 (base + BitVec.ofNat 64 off) = length.read64 (base + BitVec.ofNat 64 off) := by
    have same := event_words_disjoint length base (roundedPacket n) off 0 fit (by decide) (.inr separate)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same
  open Discv5.ShellReceive.ARM64.Linux (event_words_disjoint) in
  have endpointKeeps (off : Nat) (lo : 16 ≤ off) (hi : off + 8 ≤ 48) :
      header.read64 (base + BitVec.ofNat 64 off) = m.read64 (base + BitVec.ofNat 64 off) :=
    (tagKeeps off (by omega) (.inr lo)).trans
      ((sizeKeeps off (by omega) (by omega)).trans
        (event_words_disjoint m base n off 48 (by omega) (by decide) (.inl hi)))
  have totalSize : header.read64 base = roundedPacket n := by
    have kept := tagKeeps 0 (by decide) (.inl (by decide))
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at kept
    exact kept.trans (read64_write64 _ _ _)
  refine ⟨totalSize, read64_write64 _ _ _,
    (tagKeeps 48 (by decide) (.inr (by decide))).trans
      ((sizeKeeps 48 (by decide) (by decide)).trans (read64_write64 _ _ _)), ?_⟩
  change readEndpoint header (base + 16) = _
  unfold readEndpoint
  simp only [BitVec.add_assoc]
  rw [show (16 : Address) + 8#64 = BitVec.ofNat 64 24 from rfl,
    show (16 : Address) + 16#64 = BitVec.ofNat 64 32 from rfl,
    show (16 : Address) + 24#64 = BitVec.ofNat 64 40 from rfl]
  have ep16 := endpointKeeps 16 (by decide) (by decide)
  change header.read64 (base + 16) = _ at ep16
  rw [ep16, endpointKeeps 24 (by decide) (by decide), endpointKeeps 32 (by decide) (by decide),
    endpointKeeps 40 (by decide) (by decide)]
  rfl

theorem read_packet_event {owner out : State} (m : Memory) (peer : Discv5.ENREndpoint.Endpoint)
    (bytes : List UInt8) (fit : bytes.length ≤ packetCapacity)
    (endpoint : readEndpoint m ((event owner).base + 16) = peer)
    (payload : ∀ i : Fin bytes.length,
      m.read8 ((event owner).base + 56 + BitVec.ofNat 64 i.val) = bytes[i].toBitVec)
    (written : out.mem = zeroBytes (packetMemory m (event owner).base (BitVec.ofNat 64 bytes.length))
      ((event owner).base + BitVec.ofNat 64 (56 + bytes.length)) (tailPadding bytes.length)) :
    EventImage owner out (.datagram peer bytes) := by
  let base := (event owner).base
  let length := BitVec.ofNat 64 bytes.length
  let header := packetMemory m base length
  let start := 56 + bytes.length
  let count := tailPadding bytes.length
  have small : count ≤ 7 := Nat.le_of_lt_succ (tailPadding_lt _)
  have narrow : bytes.length ≤ 1280 := fit
  have lengthNat : length.toNat = bytes.length := Nat.mod_eq_of_lt (by omega)
  have encodedSize : roundedPacket length = BitVec.ofNat 64 (56 + bytes.length + tailPadding bytes.length) := by
    apply BitVec.eq_of_toNat_eq
    have total := roundedPacket_toNat length (by rwa [lengthNat])
    rw [total, lengthNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have paddingApart (off : Nat) (earlier : off < start) :
      ¬Within (base + BitVec.ofNat 64 start) count (base + BitVec.ofNat 64 off) := by
    rintro ⟨j, within, eq⟩
    dsimp only [start, count] at *
    exact offsets_apart base off (56+bytes.length) j (by omega) (by omega) (by omega) eq
  have padByte (off : Nat) (earlier : off < start) :
      out.mem.cells (base + BitVec.ofNat 64 off) = header.cells (base + BitVec.ofNat 64 off) :=
    written ▸ zero_keeps _ _ _ _ (paddingApart off earlier)
  have word (off : Nat) (earlier : off + 8 ≤ start) :
      out.mem.read64 (base + BitVec.ofNat 64 off) = header.read64 (base + BitVec.ofNat 64 off) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact padByte (off+i) (by omega)
  have epKept : readEndpoint out.mem (base + 16) = readEndpoint header (base + 16) := by
    unfold readEndpoint
    simp only [BitVec.add_assoc]
    rw [show (16 : Address) + 8#64 = BitVec.ofNat 64 24 from rfl,
      show (16 : Address) + 16#64 = BitVec.ofNat 64 32 from rfl,
      show (16 : Address) + 24#64 = BitVec.ofNat 64 40 from rfl]
    have port := word 16 (by dsimp [start]; omega)
    change out.mem.read64 (base + 16) = _ at port
    rw [port, word 24 (by dsimp [start]; omega), word 32 (by dsimp [start]; omega),
      word 40 (by dsimp [start]; omega)]
    rfl
  obtain ⟨sizeWord, kindWord, lengthWord, peerWord⟩ := packet_words m base length
  have first := word 0 (by dsimp [start]; omega)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at first
  refine ⟨first.trans (sizeWord.trans encodedSize), (word 8 (by dsimp [start]; omega)).trans kindWord,
    epKept.trans (peerWord.trans endpoint), (word 48 (by dsimp [start]; omega)).trans lengthWord, ?_, ?_⟩
  · intro i
    have iFit := i.isLt
    let idx := 56+i.val
    have covered (off : Nat) (fit : off + 8 ≤ 56) :
        ¬Within (base + BitVec.ofNat 64 off) 8 (base + BitVec.ofNat 64 idx) := by
      rintro ⟨j, valid, eq⟩
      dsimp only [idx] at *
      exact offsets_apart base _ _ _ (by omega) (by omega) (by omega) eq
    have noSize : ¬Within base 8 (base + BitVec.ofNat 64 idx) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using covered 0 (by decide)
    have headerByte : header.cells (base + BitVec.ofNat 64 idx) = m.cells (base + BitVec.ofNat 64 idx) := by
      change (((m.write64 (base + 48#64) length).write64 base (roundedPacket length)).write64
        (base + 8#64) 1).cells (base + BitVec.ofNat 64 idx) = _
      rw [write64_outside _ _ _ _ (covered 8 (by decide)), write64_outside _ _ _ _ noSize,
        write64_outside _ _ _ _ (covered 48 (by decide))]
    have same : out.mem.read8 (base + BitVec.ofNat 64 idx) = m.read8 (base + BitVec.ofNat 64 idx) := by
      unfold Memory.read8
      rw [padByte idx (by dsimp [idx, start]; omega), headerByte]
    have value := payload i
    rw [BitVec.add_assoc] at value
    change m.read8 (base + (BitVec.ofNat 64 56 + BitVec.ofNat 64 i.val)) = _ at value
    rw [← BitVec.ofNat_add] at value
    exact same.trans value
  · intro i inside
    rw [written]
    have zero := padded_zero header (base + BitVec.ofNat 64 start) count i small inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at zero
    exact zero

theorem execute_receive_event {api table socket deadline owner}
    (entry : Entry api table socket deadline owner) (first pollRegisters : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) :
    ∃ pollArgs call, pollArgs.arguments socket (firstInterval deadline first) ∧
      (∃ pre, Replay api owner socket owner none pre
      [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters] call none ∧ call.pc = api.receive) ∧
      ∀ (registers : Completion) (c : ReceiveCompletion socket) (d : Datagram),
        c.reply = .transferred d → receiveSenderValid call c →
        ∃ out trace,
          Replay api owner socket owner none trace
            [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters,
              .receive (receiveCall call) c registers] out none ∧
          (receiveCall call).arguments socket ∧ trace.length ≤ 146 ∧ Returned owner out ∧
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

end Discv5.ShellReceive.ARM64.Windows
