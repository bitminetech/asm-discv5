import ImportedProofs.Discv5PacketDecode.ARM64.ProtocolPath
import ImportedProofs.Discv5PacketDecode.ARM64.Unmask
import ImportedProofs.Discv5PacketDecode.ARM64.Version
import Reference.Discv5PacketDecodeLayout

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region)
open Crypto.AES128CTR.ARM64 (wrapperSuccessBudget)
open EthLibPacket.Cryptography.Aes (Block)
open EthLibPacket.Networking.Discv5 (Authdata NodeId PROTOCOL_ID mask)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

private theorem append_parts {m n : Nat} {a b : BitVec m} {c d : BitVec n} :
    a ++ c = b ++ d ↔ a = b ∧ c = d := by
  constructor
  · intro eq
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (fun x => x.extractLsb' n m) eq,
      by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (fun x => x.extractLsb' 0 n) eq⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem pack4_eq (a b c d e f g h : BitVec 8) :
    d ++ c ++ b ++ a = h ++ g ++ f ++ e ↔ a = e ∧ b = f ∧ c = g ∧ d = h := by
  simp only [append_parts]
  tauto

private theorem pack2_eq (a b c d : BitVec 8) :
    b ++ a = d ++ c ↔ a = c ∧ b = d := by rw [append_parts, and_comm]

private theorem numbered_protocol (m : Memory) (a b : Addr) :
    (wordMatches m a b ∧ halfMatches m a b) ↔
    ∀ i : Fin 6, m.read8 (a + BitVec.ofNat 64 i.val) = m.read8 (b + BitVec.ofNat 64 i.val) := by
  unfold wordMatches halfMatches Memory.read32 Memory.read16
  simp only [BitVec.add_zero, BitVec.add_assoc, show 4#64 + 1#64 = 5#64 by decide]
  rw [pack4_eq, pack2_eq]
  constructor
  · intro h i
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 := by
      have := i.isLt
      omega
    rcases cases with hi | hi | hi | hi | hi | hi
    · simpa [hi] using h.1.1
    · simpa [hi] using h.1.2.1
    · simpa [hi] using h.1.2.2.1
    · simpa [hi] using h.1.2.2.2
    · simpa [hi] using h.2.1
    · simpa [hi] using h.2.2
  · intro h
    exact ⟨⟨by simpa using h 0, h 1, h 2, h 3⟩, h 4, h 5⟩

theorem protocol_matches {m : Memory} {a b : Addr} {clear : List UInt8}
    (enough : 6 ≤ clear.length) (text : Bytes m a clear)
    (literal : ∀ i : Fin 6, m.read8 (b + BitVec.ofNat 64 i.val) = protocolBytes[i.val]!) :
    (wordMatches m a b ∧ halfMatches m a b) ↔ clear.take 6 = PROTOCOL_ID := by
  have protocolData : PROTOCOL_ID.map UInt8.toBitVec = protocolBytes := rfl
  have actualLength : (clear.take 6).length = 6 := by rw [List.length_take, Nat.min_eq_left enough]
  have expectedLength : PROTOCOL_ID.length = 6 := rfl
  rw [numbered_protocol]
  constructor
  · intro agree
    apply List.ext_get (actualLength.trans expectedLength.symm)
    intro i left right
    have iLt : i < 6 := by simpa only [actualLength] using left
    have parts := (text i (by omega)).symm.trans ((agree ⟨i, iLt⟩).trans (literal ⟨i, iLt⟩))
    have rightByte : protocolBytes[i]! = PROTOCOL_ID[i].toBitVec := by
      rw [← protocolData, getElem!_pos _ i (by rw [List.length_map]; exact right), List.getElem_map]
      rfl
    rw [rightByte] at parts
    change (clear.take 6)[i]'left = PROTOCOL_ID[i]'right
    rw [List.getElem_take]
    exact UInt8.toBitVec_inj.mp parts
  · intro eq i
    have eqI := List.getElem_of_eq eq (i := i.val) (by rw [actualLength]; exact i.isLt)
    rw [List.getElem_take] at eqI
    rw [text i.val (by have := i.isLt; omega), eqI, literal, ← protocolData]
    rw [getElem!_pos _ _ (by rw [List.length_map, expectedLength]; exact i.isLt), List.getElem_map]

private theorem be16_zero (a b : BitVec 8) :
    ((a.zeroExtend 64 <<< (8 : Nat)) ||| b.zeroExtend 64) = 0#64 ↔ a = 0#8 ∧ b = 0#8 :=
  by
    change (a.setWidth 64 <<< 8) ||| b.setWidth 64 = (0#16).setWidth 64 ↔ _
    rw [← BitVec.setWidth_append_eq_shiftLeft_setWidth_or, widen_eq (by decide)]
    rw [← BitVec.zero_append_zero (v := 8) (w := 8), append_parts]

theorem version_matches {m : Memory} {a : Addr} {clear : List UInt8}
    (enough : 8 ≤ clear.length) (bytes : Bytes m a clear) :
    be16 m (a + 6#64) (a + 7#64) = 0#64 ↔ (clear.drop 6).take 2 = [0, 0] := by
  have l6 : 6 < clear.length := by omega
  have l7 : 7 < clear.length := by omega
  have pair : (clear.drop 6).take 2 = [clear[6], clear[7]] := by
    apply List.ext_get (by simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]; omega)
    intro i inside right
    have cases : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at right; omega
    rcases cases with rfl | rfl <;> simp [List.getElem_take, List.getElem_drop]
  rw [pair, be16, be16_zero, bytes 6 l6, bytes 7 l7]
  have zeroI (x : UInt8) : x.toBitVec = 0#8 ↔ x = 0 := UInt8.toBitVec_inj
  simp [zeroI]

def initialProtocolWord (clear : List UInt8) : Prop :=
  clear[0]! = 100 ∧ clear[1]! = 105 ∧ clear[2]! = 115 ∧ clear[3]! = 99

instance (clear : List UInt8) : Decidable (initialProtocolWord clear) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

private theorem initial_word {m : Memory} {a b : Addr} {clear : List UInt8}
    (enough : 4 ≤ clear.length) (text : Bytes m a clear)
    (literal : ∀ i : Fin 6, m.read8 (b + BitVec.ofNat 64 i.val) = protocolBytes[i.val]!) :
    wordMatches m a b ↔ initialProtocolWord clear := by
  have decoded (n : Nat) (h : n < 4) : m.read8 (a + BitVec.ofNat 64 n) = clear[n]!.toBitVec := by
    rw [getElem!_pos _ _ (by omega)]
    exact text n (by omega)
  have byte0 := decoded 0 (by decide)
  have byte1 := decoded 1 (by decide)
  have byte2 := decoded 2 (by decide)
  have byte3 := decoded 3 (by decide)
  have fmt0 := literal 0
  have fmt1 := literal 1
  have fmt2 := literal 2
  have fmt3 := literal 3
  change m.read8 (b + 0#64) = 100#8 at fmt0
  change m.read8 (b + 1#64) = 105#8 at fmt1
  change m.read8 (b + 2#64) = 115#8 at fmt2
  change m.read8 (b + 3#64) = 99#8 at fmt3
  unfold wordMatches Memory.read32
  change m.read8 (a + 3#64) ++ m.read8 (a + 2#64) ++ m.read8 (a + 1#64) ++ m.read8 (a + 0#64) =
    m.read8 (b + 3#64) ++ m.read8 (b + 2#64) ++ m.read8 (b + 1#64) ++ m.read8 (b + 0#64) ↔ _
  rw [pack4_eq]
  rw [byte0, byte1, byte2, byte3, fmt0, fmt1, fmt2, fmt3]
  change (clear[0]!.toBitVec = (100 : UInt8).toBitVec ∧
    clear[1]!.toBitVec = (105 : UInt8).toBitVec ∧ clear[2]!.toBitVec = (115 : UInt8).toBitVec ∧
    clear[3]!.toBitVec = (99 : UInt8).toBitVec) ↔ initialProtocolWord clear
  simp only [UInt8.toBitVec_inj, initialProtocolWord]

theorem decisions_agree {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q) :
    decide p = decide q := by
  by_cases good : p
  · rw [decide_eq_true good, decide_eq_true (same.mp good)]
  · rw [decide_eq_false good, decide_eq_false (fun yes => good (same.mpr yes))]

def staticTrace (base sp : Addr) (clear : List UInt8) : List InstructionObservation :=
  protocolTrace base sp (decide (initialProtocolWord clear)) (decide (clear.take 6 = PROTOCOL_ID)) ++
    if clear.take 6 = PROTOCOL_ID then
      versionTrace base sp (sp + 544#64) (decide ((clear.drop 6).take 2 = [0, 0])) else []

structure StaticResult (base : Addr) (s t : State) (clear : List UInt8) : Prop where
  pc : t.pc = (if clear.take 6 = PROTOCOL_ID ∧ (clear.drop 6).take 2 ≠ [0, 0]
    then base + 236#64 else base + 612#64)
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = .Running
  reject : t.readReg64 .x0 = 6#64
  header : t.readReg64 .x21 = s.readReg64 .x21
  total : t.readReg64 .x23 = s.readReg64 .x23
  clearPtr : t.readReg64 .x24 = clearBase s

theorem static_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State} {clear : List UInt8}
    (pc : s.pc = base + 176#64) (code : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (enough : 8 ≤ clear.length) (plain : Bytes s.mem (clearBase s) clear)
    (literal : ∀ i : Fin 6, s.mem.read8 (base + protocolOffset + BitVec.ofNat 64 i.val) = protocolBytes[i.val]!)
    (wordA : s.mem.canRead (clearBase s) 4 = true)
    (wordB : s.mem.canRead (base + protocolOffset) 4 = true)
    (halfA : s.mem.canRead (clearBase s + 4#64) 2 = true)
    (halfB : s.mem.canRead (base + protocolOffset + 4#64) 2 = true)
    (read6 : s.mem.canRead (clearBase s + 6#64) 1 = true)
    (read7 : s.mem.canRead (clearBase s + 7#64) 1 = true) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧
      events.length ≤ 15 ∧ StaticResult base s t clear ∧ events = staticTrace base s.sp clear := by
  obtain ⟨t, events, ran, bound, sameMem, sp, running, bad, header, total, atClear, done, measured⟩ :=
    protocolPath (copy := copy) (ctr := ctr) (loadBE := loadBE) pc code live wordA wordB halfA halfB
  have protocolCorrect := protocol_matches (by omega) plain literal
  have firstWord := initial_word (by omega) plain literal
  have firstEvent : events = protocolTrace base s.sp (decide (initialProtocolWord clear))
      (decide (clear.take 6 = PROTOCOL_ID)) := measured.trans (by rw [decisions_agree firstWord, decisions_agree protocolCorrect])
  by_cases good : clear.take 6 = PROTOCOL_ID
  · rw [if_pos (protocolCorrect.mpr good)] at done
    obtain ⟨vers, versionRun, cost, exitPC, versionEvent⟩ :=
      version_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) done (ran.keeps_code code) running
        (by rw [sameMem, atClear]; exact read6) (by rw [sameMem, atClear]; exact read7)
    let u := versionExit (versionRead t)
    have atExit : u.pc = (if clear.take 6 = PROTOCOL_ID ∧ (clear.drop 6).take 2 ≠ [0, 0]
      then base + 236#64 else base + 612#64) := by
      rw [exitPC, sameMem, atClear]
      have zeroCorrect := version_matches enough plain
      by_cases v : (clear.drop 6).take 2 = [0, 0]
      · simp [good, v, zeroCorrect.mpr v]
      · simp [good, v, mt zeroCorrect.mp v]
    have exactTrace : events ++ vers = staticTrace base s.sp clear := by
      unfold staticTrace
      rw [if_pos good, firstEvent, versionEvent, sameMem, sp, atClear,
        decisions_agree (version_matches enough plain), clearBase]
    refine ⟨u, _, ran.append versionRun, by rw [List.length_append, cost]; omega,
      ⟨atExit, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, exactTrace⟩
    all_goals
      unfold u versionExit
      split
      all_goals
        first
        | exact sameMem
        | exact sp
        | exact running
        | simpa [versionRead, readBE16, State.writeReg64, State.setPC, State.advancePC, State.readReg64,
            RegFile.read, RegFile.write] using bad
        | simpa [versionRead, readBE16, State.writeReg64, State.setPC, State.advancePC, State.readReg64,
            RegFile.read, RegFile.write] using header
        | simpa [versionRead, readBE16, State.writeReg64, State.setPC, State.advancePC, State.readReg64,
            RegFile.read, RegFile.write] using total
        | simpa [versionRead, readBE16, State.writeReg64, State.setPC, State.advancePC, State.readReg64,
            RegFile.read, RegFile.write, clearBase] using atClear
  · rw [if_neg (mt protocolCorrect.mp good)] at done
    exact ⟨t, events, ran, by omega, ⟨by simp [good, done], sameMem, sp, running, bad, header, total, atClear⟩, by simp [firstEvent, staticTrace, good]⟩

theorem Entry.static_header {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (size : wellSized packet) (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base)) :
    ∃ (u t : State) (events aesEvents : List InstructionObservation) (iv : Block),
      let clear := mask nodeId iv (masked packet.bytes)
      LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧
      events.length ≤ 63 + 5 * (masked packet.bytes).length +
        wrapperSuccessBudget (maskInputList packet.bytes).bytes.size ∧
      Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      47 ≤ clear.length ∧ StaticResult base u t clear ∧ t.sp = localBase s ∧
      t.readReg64 .x21 = s.readReg64 .x2 ∧ t.readReg64 .x23 = BitVec.ofNat 64 packet.bytes.size ∧
      t.readReg64 .x24 = localBase s + 544#64 ∧
      Bytes t.mem (t.readReg64 .x24) clear ∧ Bytes t.mem (s.readReg64 .x2) iv.toList ∧
      (∀ e ∈ aesEvents, Crypto.Baseline.CallAccess (scope base copy ctr loadBE s packet.size)
        (observedAccessEvent e)) ∧
      (∀ p, ¬(stackBuffer s).Contains p → t.mem.cells p = (maskMemory s packet).cells p) ∧
      (∀ p, (saveBuffer s).Contains p → t.mem.cells p = (Crypto.HMACSHA256.ARM64.frameMem s 96#64).cells p) ∧
      ∃ masking, MaskTrace base copy ctr s packet nodeId iv masking aesEvents ∧
        events = masking ++ staticTrace base (localBase s) clear := by
  obtain ⟨u, events, aesEvents, iv, run, steps, ivAnswer, pc, sp, live, header, total, plain, ivBytes,
    access, frame, saved, exactMask⟩ := entry.unmask size placed
  let clear := mask nodeId iv (masked packet.bytes)
  have enough : 47 ≤ clear.length := (decoded_size nodeId iv packet.bytes size.1).1
  have purePointer : clearBase u = localBase s + 544#64 := by rw [clearBase, sp]
  have clearRead (off n : Nat) (bound : off + n ≤ 8) :
      u.mem.canRead (clearBase u + BitVec.ofNat 64 off) n = true := by
    apply linked_preserves_read run
    have address : clearBase u + BitVec.ofNat 64 off = (stackBuffer s).base + BitVec.ofNat 64 (1968 + off) := by
      rw [purePointer, local_base_eq, BitVec.ofNat_add, BitVec.add_assoc (stackBuffer s).base 1424#64 544#64,
        show 1424#64 + 544#64 = 1968#64 by decide, BitVec.add_assoc]
    rw [address]
    exact caller_region_read _ _ entry.stackAccess.valid entry.stackAccess.bytes (1968 + off) n
      (by change 1968 + off + n ≤ 2560; omega)
  have formatRead (off n : Nat) (bound : off + n ≤ 6) :
      u.mem.canRead (base + protocolOffset + BitVec.ofNat 64 off) n = true :=
    linked_preserves_read run _ _ (caller_region_read _ _ entry.formatAccess.valid entry.formatAccess.bytes off n bound)
  have protocol (i : Fin 6) : u.mem.read8 (base + protocolOffset + BitVec.ofNat 64 i.val) = protocolBytes[i.val]! := by
    let p := base + protocolOffset + BitVec.ofNat 64 i.val
    have inside : (formatRegion base).Contains p :=
      caller_region_contains_offset _ entry.formatAccess.valid i.val i.isLt
    have apart (e : (scope base copy ctr loadBE s packet.size).exclusive p) : False :=
      entry.exclusive p e (.inr (.inr (.inl inside)))
    rw [read8_of_cell p ((frame p (fun h => apart (.inr h))).trans
      (entry.maskMemory_frame p (fun h => apart (.inl h)) (fun h => apart (.inr h))))]
    exact entry.format i
  obtain ⟨t, tail, suffix, cost, done, exactTail⟩ := static_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc (run.keeps_code entry.wrapperImage) live (clear := clear) (by omega) (by rw [purePointer]; exact plain) protocol
    (by simpa using clearRead 0 4 (by decide)) (by simpa using formatRead 0 4 (by decide))
    (clearRead 4 2 (by decide)) (formatRead 4 2 (by decide)) (clearRead 6 1 (by decide))
    (clearRead 7 1 (by decide))
  have atClear := done.clearPtr.trans purePointer
  refine ⟨u, t, events ++ tail, aesEvents, iv, run.append suffix, ?_, ivAnswer, enough, done,
    done.stack.trans sp, done.header.trans header, done.total.trans total, atClear, ?_, ?_, access, ?_, ?_, ⟨events, exactMask, by rw [exactTail, sp]⟩⟩
  · rw [List.length_append]
    omega
  · rw [done.memory, atClear]
    exact plain
  · rw [done.memory]
    exact ivBytes
  · rw [done.memory]
    exact frame
  · rw [done.memory]
    exact saved

end Discv5.PacketDecode.ARM64
