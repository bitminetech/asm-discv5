import Proofs.Discv5ENREndpointX86_64Run
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ENREndpoint.X86_64

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1250000

open X86
open Discv5.Bucket.X86_64 (read_written_byte read_write_word readN_bit)

private theorem offset_ne {p : Val} {i j : Nat} (ki : i < 2^64) (kj : j < 2^64) (ne : i ≠ j) :
    p + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
  intro h
  have h' := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp h)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ki, Nat.mod_eq_of_lt kj] at h'
  exact ne h'

private theorem readOther (m : Mem) (p v : Val) (off wr width : Nat)
    (small : off + 8 ≤ 32) (fits : wr + width ≤ 32)
    (apart : off + 8 ≤ wr ∨ wr + width ≤ off) :
    (m.writeN (p + BitVec.ofNat 64 wr) v width).readSize .q (p + BitVec.ofNat 64 off) =
      m.readSize .q (p + BitVec.ofNat 64 off) := by
  unfold Mem.readSize
  apply readN_congr
  intro i hi
  apply writeN_frame
  intro j hj
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  change i < 8 at hi
  exact offset_ne (by omega) (by omega) (by omega)

private theorem clear0 (s : Cpu) : (clearOutput s).readSize .q (destination s) = 0 := by
  have address : destination s = destination s + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  conv => lhs; arg 3; rw [address]
  unfold clearOutput
  rw [readOther _ _ _ 0 24 8 (by decide) (by decide) (by decide),
    readOther _ _ _ 0 16 8 (by decide) (by decide) (by decide),
    readOther _ _ _ 0 8 8 (by decide) (by decide) (by decide)]
  simpa only [BitVec.add_zero] using read_write_word s.mem (destination s) 0

private theorem clear8 (s : Cpu) : (clearOutput s).readSize .q (destination s + 8#64) = 0 := by
  unfold clearOutput
  rw [readOther _ _ _ 8 24 8 (by decide) (by decide) (by decide),
    readOther _ _ _ 8 16 8 (by decide) (by decide) (by decide)]
  exact read_write_word _ _ _

private theorem clear16 (s : Cpu) : (clearOutput s).readSize .q (destination s + 16#64) = 0 := by
  unfold clearOutput
  rw [readOther _ _ _ 16 24 8 (by decide) (by decide) (by decide)]
  exact read_write_word _ _ _

private theorem clear24 (s : Cpu) : (clearOutput s).readSize .q (destination s + 24#64) = 0 :=
  read_write_word _ _ _

private theorem clearRead (s : Cpu) : readEndpoint (clearOutput s) (destination s) = Endpoint.empty := by
  simp only [readEndpoint, clear0, clear8, clear16, clear24, Endpoint.empty]

private theorem lowWordFromDword (m : Mem) (p : Val) (v : BitVec 32)
    (zero : ∀ i, 4 ≤ i → i < 8 → m.read (p + BitVec.ofNat 64 i) = 0) :
    (m.writeN p (v.zeroExtend 64) 4).readSize .q p = v.zeroExtend 64 := by
  refine Eq.trans ?_ (read_write_word m p (v.zeroExtend 64))
  change (m.writeN p (v.zeroExtend 64) 4).readN p 8 = (m.writeN p (v.zeroExtend 64) 8).readN p 8
  apply readN_congr
  intro i hi
  change i < 8 at hi
  by_cases low : i < 4
  · rw [read_written_byte _ _ _ 4 _ low (by decide), read_written_byte _ _ _ 8 _ hi (by decide)]
  · rw [writeN_frame _ _ _ _ 4 (by intro j hj; exact offset_ne (by omega) (by omega) (by omega)),
      zero i (by omega) hi, read_written_byte _ _ _ 8 _ hi (by decide)]
    apply BitVec.eq_of_getLsbD_eq
    intro bit valid
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    change (0#8).getLsbD bit = (decide (bit < 8) && (v.setWidth 64).getLsbD (8 * i + bit))
    rw [BitVec.getLsbD_setWidth,
      BitVec.getLsbD_of_ge v _ (by omega : 32 ≤ 8 * i + bit)]
    simp

private theorem storeZeroBase (m : Mem) (p v : Val) (n : Nat) :
    m.writeN p v n = m.writeN (p + BitVec.ofNat 64 0) v n := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

private theorem readZeroBase (m : Mem) (p : Val) :
    m.readSize .q p = m.readSize .q (p + BitVec.ofNat 64 0) := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

private theorem copy4 (m : Mem) (p port : Val) (ip : BitVec 32)
    (zeros : ∀ i, 4 ≤ i → i < 8 → m.read (p + 16#64 + BitVec.ofNat 64 i) = 0)
    (hi : m.readSize .q (p + 24#64) = 0) :
    readEndpoint (((m.writeN p port 8).writeN (p + 8#64) 4 8).writeN
      (p + 16#64) (ip.zeroExtend 64) 4) p = ⟨port, 4, ip.zeroExtend 64, 0⟩ := by
  rw [storeZeroBase m p port 8]
  let a := m.writeN (p + BitVec.ofNat 64 0) port 8
  let b := a.writeN (p + 8#64) 4 8
  let c := b.writeN (p + 16#64) (ip.zeroExtend 64) 4
  change readEndpoint c p = _
  have word0 : c.readSize .q p = port := by
    unfold c b
    rw [readZeroBase _ p, readOther _ p _ 0 16 4 (by decide) (by decide) (by decide),
      readOther _ p _ 0 8 8 (by decide) (by decide) (by decide)]
    exact read_write_word m (p + BitVec.ofNat 64 0) port
  have word8 : c.readSize .q (p + 8#64) = 4 := by
    unfold c
    rw [readOther _ p _ 8 16 4 (by decide) (by decide) (by decide)]
    exact read_write_word a (p + 8#64) 4
  have word16 : c.readSize .q (p + 16#64) = ip.zeroExtend 64 := by
    unfold c
    apply lowWordFromDword
    intro i low valid
    have skip (off : Nat) (small : off + 8 ≤ 32) (apart : ∀ j < 8, 16 + i ≠ off + j)
        (mem : Mem) (v : Val) :
        (mem.writeN (p + BitVec.ofNat 64 off) v 8).read (p + 16#64 + BitVec.ofNat 64 i) =
          mem.read (p + 16#64 + BitVec.ofNat 64 i) := by
      apply writeN_frame
      intro j hj
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact offset_ne (by omega) (by omega) (apart j hj)
    unfold b a
    rw [skip 8 (by decide) (by omega), skip 0 (by decide) (by omega)]
    exact zeros i low valid
  have word24 : c.readSize .q (p + 24#64) = 0 := by
    unfold c b a
    rw [readOther _ p _ 24 16 4 (by decide) (by decide) (by decide),
      readOther _ p _ 24 8 8 (by decide) (by decide) (by decide),
      readOther _ p _ 24 0 8 (by decide) (by decide) (by decide)]
    exact hi
  simp only [readEndpoint, word0, word8, word16, word24]

private theorem clearPadding (s : Cpu) (i : Nat) (inside : i < 8) :
    (clearOutput s).read (destination s + 16#64 + BitVec.ofNat 64 i) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit valid
  have zeros : ((clearOutput s).readN (destination s + 16#64) 8).getLsbD (8 * i + bit) = false := by
    have h : (clearOutput s).readN (destination s + 16#64) 8 = 0 := clear16 s
    rw [h]
    simp
  rw [readN_bit _ _ 8 i bit inside valid (by omega)] at zeros
  simpa using zeros

private theorem finish4Read (s : Cpu) :
    readEndpoint (finishIPv4 s) (destination s) =
      ⟨(fields s.mem (source s)).port4, 4, (fields s.mem (source s)).ip4.zeroExtend 64, 0⟩ :=
  copy4 (clearOutput s) (destination s) (fields s.mem (source s)).port4
    (fields s.mem (source s)).ip4 (fun i _ hi => clearPadding s i hi) (clear24 s)

private theorem copy6 (m : Mem) (p port low high : Val) :
    readEndpoint ((((m.writeN p port 8).writeN (p + 8#64) 6 8).writeN
      (p + 16#64) low 8).writeN (p + 24#64) high 8) p = ⟨port, 6, low, high⟩ := by
  rw [storeZeroBase m p port 8]
  let a := m.writeN (p + BitVec.ofNat 64 0) port 8
  let b := a.writeN (p + 8#64) 6 8
  let c := b.writeN (p + 16#64) low 8
  let d := c.writeN (p + 24#64) high 8
  change readEndpoint d p = _
  have word0 : d.readSize .q p = port := by
    unfold d c b
    rw [readZeroBase _ p, readOther _ p _ 0 24 8 (by decide) (by decide) (by decide),
      readOther _ p _ 0 16 8 (by decide) (by decide) (by decide),
      readOther _ p _ 0 8 8 (by decide) (by decide) (by decide)]
    exact read_write_word m (p + BitVec.ofNat 64 0) port
  have word8 : d.readSize .q (p + 8#64) = 6 := by
    unfold d c
    rw [readOther _ p _ 8 24 8 (by decide) (by decide) (by decide),
      readOther _ p _ 8 16 8 (by decide) (by decide) (by decide)]
    exact read_write_word a _ _
  have word16 : d.readSize .q (p + 16#64) = low := by
    unfold d
    rw [readOther _ p _ 16 24 8 (by decide) (by decide) (by decide)]
    exact read_write_word b _ _
  have word24 : d.readSize .q (p + 24#64) = high := read_write_word c _ _
  simp only [readEndpoint, word0, word8, word16, word24]

theorem rendered_reference (s : Cpu) :
    readEndpoint (rendered s) (destination s) = (reference (fields s.mem (source s))).2 := by
  by_cases four : accepts4 (fields s.mem (source s)) = true
  · simpa only [rendered, reference, if_pos four] using finish4Read s
  · by_cases six : accepts6 (fields s.mem (source s)) = true
    · have h := copy6 (clearOutput s) (destination s) (selectedPort6 (fields s.mem (source s)))
        (fields s.mem (source s)).ip6Low (fields s.mem (source s)).ip6High
      simpa only [rendered, reference, if_neg four, if_pos six] using h
    · simpa only [rendered, reference, if_neg four, if_neg six] using clearRead s

end Discv5.ENREndpoint.X86_64
