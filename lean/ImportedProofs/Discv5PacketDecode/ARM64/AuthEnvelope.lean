import ImportedProofs.Discv5PacketDecode.ARM64.AuthGuards

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def badEnvelope (flag : UInt8) (packetSize count : Nat) : Prop :=
  (flag ≠ 1 ∧ packetSize < 87) ∨ packetSize < 39 + count ∨ 473 < count

instance (flag : UInt8) (packetSize count : Nat) : Decidable (badEnvelope flag packetSize count) :=
  inferInstanceAs (Decidable ((flag ≠ 1 ∧ packetSize < 87) ∨ packetSize < 39 + count ∨ 473 < count))

theorem flag_is_one (flag : UInt8) : flag.toBitVec.zeroExtend 64 = 1#64 ↔ flag = 1 := by
  have oneEq (v : BitVec 8) : v.zeroExtend 64 = 1#64 ↔ v = 1#8 := widen_eq (by decide) v (1#8)
  rw [oneEq]
  exact UInt8.toBitVec_inj

theorem auth_envelope_agrees (flag : UInt8) (packetSize count : Nat)
    (sized : 39 ≤ packetSize) (bounded : packetSize < 2^64)
    (n : Addr) (number : n.toNat = count) :
    envelopeFailure (flag.toBitVec.zeroExtend 64) (BitVec.ofNat 64 packetSize - 39#64) n ↔
      badEnvelope flag packetSize count := by
  have sizeNat : (BitVec.ofNat 64 packetSize).toNat = packetSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  have remainingNat : (BitVec.ofNat 64 packetSize - 39#64).toNat = packetSize - 39 := by
    rw [BitVec.toNat_sub_of_le (by change 39 ≤ (BitVec.ofNat 64 packetSize).toNat; rwa [sizeNat]), sizeNat]
    rfl
  unfold envelopeFailure badEnvelope
  simp only [remainingNat, number, ne_eq, flag_is_one]
  have short : packetSize - 39 < 48 ↔ packetSize < 87 := by omega
  have over : packetSize - 39 < count ↔ packetSize < 39 + count := by omega
  rw [short, over]

structure EnvelopeResult (base : Addr) (s t : State) (flag : UInt8) (packetSize : Nat)
    (clear : List UInt8) : Prop where
  pc : t.pc = if badEnvelope flag packetSize (authSize clear) then base + 612#64 else base + 312#64
  live : t.status = .Running
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  reject : t.readReg64 .x0 = 6#64
  header : t.readReg64 .x21 = s.readReg64 .x21
  clearAddress : t.readReg64 .x24 = s.readReg64 .x24
  flagValue : t.readReg64 .x25 = flag.toBitVec.zeroExtend 64
  count : (t.readReg64 .x26).toNat = authSize clear

theorem auth_envelope_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {flag : UInt8} {packetSize : Nat} {clear : List UInt8}
    (pc : s.pc = base + 260#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (read21 : s.mem.canRead (s.readReg64 .x24 + 21#64) 1 = true)
    (read22 : s.mem.canRead (s.readReg64 .x24 + 22#64) 1 = true)
    (tag : s.readReg64 .x25 = flag.toBitVec.zeroExtend 64)
    (minimum : 39 ≤ packetSize) (maximum : packetSize < 2^64)
    (packetCount : s.readReg64 .x23 = BitVec.ofNat 64 packetSize)
    (enough : 23 ≤ clear.length) (plain : Bytes s.mem (s.readReg64 .x24) clear) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧
      events.length ≤ 13 ∧ EnvelopeResult base s t flag packetSize clear ∧
      events = authLengthTrace (base + 260#64) s.sp (s.readReg64 .x24) ++ envelopeGuardTrace base s.sp
        (flag.toBitVec.zeroExtend 64) (BitVec.ofNat 64 packetSize - 39#64) (BitVec.ofNat 64 (authSize clear)) := by
  let a := authLengthRegs s
  have effect := auth_length_effect s read21 read22
  have regs := auth_length_regs s
  have before := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (auth_length_checked calls) pc code
    (show (runDecoded authLengthOps s).status = .Running by rw [effect]; exact live)
  rw [effect] at before
  have entryPC : a.pc = base + 280#64 := by
    rw [regs.1, pc, BitVec.add_assoc]
    rfl
  obtain ⟨t, tail, suffix, bound, frame, atExit, guardEvents⟩ := auth_guards_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    entryPC (before.keeps_code code) (show a.status = .Running from live)
  have count : (a.readReg64 .x26).toNat = authSize clear := by
    rw [regs.2.2.2.2.1, auth_size_be16 enough plain]
  have flagValue : a.readReg64 .x25 = flag.toBitVec.zeroExtend 64 := regs.2.2.2.2.2.2.2.1.trans tag
  have correct : t.pc = if badEnvelope flag packetSize (authSize clear) then base + 612#64 else base + 312#64 := by
    rw [atExit, flagValue, regs.2.2.2.1, packetCount]
    have agree := auth_envelope_agrees flag packetSize _ minimum maximum _ count
    by_cases bad : badEnvelope flag packetSize (authSize clear)
    · rw [if_pos bad, if_pos (agree.mpr bad)]
    · rw [if_neg bad, if_neg (mt agree.mp bad)]
  refine ⟨t, _, before.append suffix, ?_, ⟨correct, frame.live.trans live, frame.memory.trans regs.2.1,
    frame.stack.trans regs.2.2.2.2.2.2.2.2.1,
    (frame.reg .x0 (by decide)).trans regs.2.2.1,
    (frame.reg .x21 (by decide)).trans regs.2.2.2.2.2.1,
    (frame.reg .x24 (by decide)).trans regs.2.2.2.2.2.2.1,
    (frame.reg .x25 (by decide)).trans flagValue,
    by rw [frame.reg .x26 (by decide), count]⟩, ?_⟩
  · rw [List.length_append]
    change 5 + tail.length ≤ 13
    omega
  · have countWord : a.readReg64 .x26 = BitVec.ofNat 64 (authSize clear) := by
      rw [← count, BitVec.ofNat_toNat]
      simp
    rw [auth_length_trace s read21 read22, pc, guardEvents, regs.2.2.2.2.2.2.2.2.1,
      flagValue, regs.2.2.2.1, packetCount, countWord]

end Discv5.PacketDecode.ARM64
