import Proofs.Discv5SessionPutX86_64CopyBytes
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (readBytes readBytes_length)
open Discv5.SessionPut.ExpectedX86_64
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

theorem slot_effect_of_bytes (s t : Cpu) (result : t.regs.rax = selectedAddress s)
    (id : ∀ i < 32, t.mem.read (selectedAddress s + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.rsi + BitVec.ofNat 64 i))
    (ep : ∀ i < 32, t.mem.read (selectedAddress s + 32#64 + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.rdx + BitVec.ofNat 64 i))
    (mark : ∀ i < 8, t.mem.read (selectedAddress s + 64#64 + BitVec.ofNat 64 i) =
      Discv5.SessionPut.scalarByte (Discv5.SessionPut.saturatedMarker (s.mem.readSize .q (s.regs.rdi + 24#64))) i)
    (counter : ∀ i < 8, t.mem.read (selectedAddress s + 104#64 + BitVec.ofNat 64 i) = 0#8)
    (key1 : ∀ i < 8, t.mem.read (selectedAddress s + 72#64 + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.rcx + BitVec.ofNat 64 i))
    (key2 : ∀ i < 8, t.mem.read (selectedAddress s + 80#64 + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.rcx + 8#64 + BitVec.ofNat 64 i))
    (key3 : ∀ i < 8, t.mem.read (selectedAddress s + 88#64 + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.r8 + BitVec.ofNat 64 i))
    (key4 : ∀ i < 8, t.mem.read (selectedAddress s + 96#64 + BitVec.ofNat 64 i) =
      s.mem.read (s.regs.r8 + 8#64 + BitVec.ofNat 64 i)) : SlotEffect s t := by
  refine ⟨result, ?_⟩
  apply List.ext_getElem (by simp [readBytes_length])
  intro i hi _
  have bound : i < 112 := by simpa [readBytes_length] using hi
  rw [read_index t.mem (selectedAddress s) 112 i bound]
  simp only [List.getElem_map, List.getElem_range, Discv5.SessionPut.payloadByte,
    expectedPayload, Discv5.SessionPut.inserted]
  have addr (n : Nat) (hn : n ≤ i) :
      selectedAddress s + BitVec.ofNat 64 i =
        selectedAddress s + BitVec.ofNat 64 n + BitVec.ofNat 64 (i - n) := by
    have e : BitVec.ofNat 64 i = BitVec.ofNat 64 n + BitVec.ofNat 64 (i - n) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_of_le hn]
    rw [e, BitVec.add_assoc]
  by_cases a : i < 32
  · simpa [a] using id i a
  · by_cases b : i < 64
    · have e := ep (i - 32) (by omega)
      rw [addr 32 (by omega)]
      simpa [a, b, BitVec.ofNat_add, BitVec.add_assoc] using e
    · by_cases c : i < 72
      · have e := mark (i - 64) (by omega)
        rw [addr 64 (by omega)]
        simpa [a, b, c, BitVec.ofNat_add, BitVec.add_assoc] using e
      · by_cases d : i < 80
        · have e := key1 (i - 72) (by omega)
          rw [addr 72 (by omega)]
          have lt88 : i < 88 := by omega
          simpa [a, b, c, lt88, BitVec.ofNat_add, BitVec.add_assoc] using e
        · by_cases e80 : i < 88
          · have e := key2 (i - 80) (by omega)
            rw [addr 80 (by omega)]
            have index' : i - 72 = 8 + (i - 80) := by omega
            simpa [a, b, c, e80, index', BitVec.ofNat_add, BitVec.add_assoc] using e
          · by_cases f : i < 96
            · have e := key3 (i - 88) (by omega)
              rw [addr 88 (by omega)]
              have lt104 : i < 104 := by omega
              simpa [a, b, c, e80, lt104, BitVec.ofNat_add, BitVec.add_assoc] using e
            · by_cases g : i < 104
              · have e := key4 (i - 96) (by omega)
                rw [addr 96 (by omega)]
                have index' : i - 88 = 8 + (i - 96) := by omega
                simpa [a, b, c, e80, g, index', BitVec.ofNat_add, BitVec.add_assoc] using e
              · have e := counter (i - 104) (by omega)
                rw [addr 104 (by omega)]
                simpa [a, b, c, e80, g, BitVec.ofNat_add, BitVec.add_assoc,
                  Discv5.SessionPut.scalarByte] using e

theorem entry_slot_effect {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s) (keys : KeySources s) (regions : FrameRegions s) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧ SlotEffect s t ∧ Frame s t := by
  obtain ⟨t, events, run, pc, result, id, ep, mark, counter, key1, key2, key3, key4, frame⟩ :=
    entry_return_copied_bytes p source clock keys regions
  exact ⟨t, events, run, pc, slot_effect_of_bytes s t result id ep mark counter key1 key2 key3 key4, frame⟩

end Discv5.SessionPut.X86_64
