import Proofs.Discv5ShellEndpointX86_64Projection

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word read_written_byte writeN_outside readN_bit)
open Discv5.ShellSockaddr.X86_64 (readN_from)

def lane (m : Mem) (p : Address) (off : Nat) : Address := m.readSize .q (p + BitVec.ofNat 64 off)
def qword (m : Mem) (p : Address) (off : Nat) (v : Address) : Mem := m.writeSize .q (p + BitVec.ofNat 64 off) v
def dword (m : Mem) (p : Address) (off : Nat) (v : Address) : Mem := m.writeSize .d (p + BitVec.ofNat 64 off) v

theorem lane_own (m : Mem) (p : Address) (off : Nat) (v : Address) :
    lane (qword m p off v) p off = v := read_write_word _ _ _

theorem lane_other (m : Mem) (p : Address) (rd wr : Nat) (size : Size) (v : Address)
    (fitsR : rd + 8 ≤ 32) (fitsW : wr + size.bytes ≤ 32)
    (apart : rd + 8 ≤ wr ∨ wr + size.bytes ≤ rd) :
    lane (m.writeSize size (p+BitVec.ofNat 64 wr) v) p rd = lane m p rd := by
  unfold lane Mem.readSize
  apply readN_from
  intro i bound
  unfold Mem.writeSize
  apply writeN_outside
  intro j within alias
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at alias
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp alias)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rd+i < 2^64 by change i < 8 at bound; omega),
    Nat.mod_eq_of_lt (show wr+j < 2^64 by omega)] at same
  change i < 8 at bound
  omega

theorem word_in_zero (m : Mem) (p : Address) (v : Address) (zero : m.readSize .q p = 0#64) :
    (m.writeSize .d p v).readSize .q p = Value.trunc .d v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i within
  let byte := i / 8
  let bit := i % 8
  have eq : 8*byte+bit = i := by dsimp [byte,bit]; omega
  have byte8 : byte < 8 := by dsimp [byte]; omega
  have bit8 : bit < 8 := by dsimp [bit]; omega
  have h := readN_bit (m.writeSize .d p v) p 8 byte bit byte8 bit8 (by omega)
  rw [eq] at h
  change ((m.writeSize .d p v).readSize .q p).getLsbD i = _ at h
  rw [h]
  by_cases b : byte < 4
  · have stored := read_written_byte m p v 4 byte b (by decide)
    change (m.writeSize .d p v).read (p+BitVec.ofNat 64 byte) = _ at stored
    rw [stored, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    have low : i < 32 := by omega
    simp [bit8, eq, Value.trunc_getLsbD_low .d v i low]
  · have same : (m.writeSize .d p v).read (p+BitVec.ofNat 64 byte) = m.read (p+BitVec.ofNat 64 byte) := by
      unfold Mem.writeSize
      apply writeN_outside
      intro j fit alias
      have z := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp alias)
      change j < 4 at fit
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show byte < 2^64 by omega),
        Nat.mod_eq_of_lt (show j < 2^64 by omega)] at z
      omega
    rw [same, ← readN_bit m p 8 byte bit byte8 bit8 (by omega), eq]
    change (m.readSize .q p).getLsbD i = _
    rw [zero, BitVec.getLsbD_zero, Value.trunc_getLsbD_high _ _ _ (by change 32 ≤ i; omega)]

theorem port_lanes (s : Cpu) :
    lane (portMemory s) (output s) 0 = byteSwapped s ∧
    lane (portMemory s) (output s) 8 = 0 ∧
    lane (portMemory s) (output s) 16 = 0 ∧
    lane (portMemory s) (output s) 24 = 0 := by
  let p := output s
  let a := qword s.mem p 0 0
  let b := qword a p 8 0
  let c := qword b p 16 0
  let d := qword c p 24 0
  let e := qword d p 0 (byteSwapped s)
  change lane e p 0 = _ ∧ lane e p 8 = _ ∧ lane e p 16 = _ ∧ lane e p 24 = _
  refine ⟨lane_own d p 0 _, ?_, ?_, ?_⟩
  · unfold e
    rw [qword, lane_other _ _ 8 0 .q _ (by decide) (by decide) (by decide)]
    unfold d
    rw [qword, lane_other _ _ 8 24 .q _ (by decide) (by decide) (by decide)]
    unfold c
    rw [qword, lane_other _ _ 8 16 .q _ (by decide) (by decide) (by decide)]
    exact lane_own a p 8 0
  · unfold e
    rw [qword, lane_other _ _ 16 0 .q _ (by decide) (by decide) (by decide)]
    unfold d
    rw [qword, lane_other _ _ 16 24 .q _ (by decide) (by decide) (by decide)]
    exact lane_own b p 16 0
  · unfold e
    rw [qword, lane_other _ _ 24 0 .q _ (by decide) (by decide) (by decide)]
    exact lane_own c p 24 0

theorem read_endpoint (m : Mem) (p : Address) :
    readEndpoint m p = ⟨lane m p 0, lane m p 8, lane m p 16, lane m p 24⟩ := by
  unfold readEndpoint lane
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

theorem output_rejected (s : Cpu) :
    readEndpoint (portMemory s) (output s) = ⟨byteSwapped s, 0, 0, 0⟩ := by
  obtain ⟨a,b,c,d⟩ := port_lanes s
  rw [read_endpoint, a,b,c,d]

theorem output4 (s : Cpu) (v : Address) :
    readEndpoint (memory4 s v) (output s) = ⟨byteSwapped s, 4, Value.trunc .d v, 0⟩ := by
  let p := output s
  let a := portMemory s
  let b := dword a p 16 v
  let c := qword b p 8 4
  change readEndpoint c p = _
  obtain ⟨port, _, emptyLow, emptyHigh⟩ := port_lanes s
  have eq0 := (lane_other b p 0 8 .q 4 (by decide) (by decide) (by decide)).trans
    ((lane_other a p 0 16 .d v (by decide) (by decide) (by decide)).trans port)
  have eq8 := lane_own b p 8 4
  have eq16 := (lane_other b p 16 8 .q 4 (by decide) (by decide) (by decide)).trans
    (word_in_zero a (p+16#64) v emptyLow)
  have eq24 := (lane_other b p 24 8 .q 4 (by decide) (by decide) (by decide)).trans
    ((lane_other a p 24 16 .d v (by decide) (by decide) (by decide)).trans emptyHigh)
  rw [read_endpoint]
  change (⟨lane c p 0, lane c p 8, lane c p 16, lane c p 24⟩ : Discv5.ENREndpoint.Endpoint) = _
  change lane c p 0 = _ at eq0
  change lane c p 16 = _ at eq16
  change lane c p 24 = _ at eq24
  rw [eq0, eq8, eq16, eq24]

theorem output6 (s : Cpu) :
    readEndpoint (memory6 s) (output s) =
      ⟨byteSwapped s, 6, s.mem.readSize .q (input s+8#64), s.mem.readSize .q (input s+16#64)⟩ := by
  let p := output s
  let a := portMemory s
  let lo := s.mem.readSize .q (input s+8#64)
  let hi := s.mem.readSize .q (input s+16#64)
  let b := qword a p 16 lo
  let c := qword b p 24 hi
  let d := qword c p 8 6
  change readEndpoint d p = _
  have eq0 := (lane_other c p 0 8 .q 6 (by decide) (by decide) (by decide)).trans
    ((lane_other b p 0 24 .q hi (by decide) (by decide) (by decide)).trans
      ((lane_other a p 0 16 .q lo (by decide) (by decide) (by decide)).trans (port_lanes s).1))
  have eq8 := lane_own c p 8 6
  have eq16 := (lane_other c p 16 8 .q 6 (by decide) (by decide) (by decide)).trans
    ((lane_other b p 16 24 .q hi (by decide) (by decide) (by decide)).trans (lane_own a p 16 lo))
  have eq24 := (lane_other c p 24 8 .q 6 (by decide) (by decide) (by decide)).trans (lane_own b p 24 hi)
  change lane d p 0 = _ at eq0
  change lane d p 16 = _ at eq16
  change lane d p 24 = _ at eq24
  rw [read_endpoint, eq0, eq8, eq16, eq24]

end Discv5.ShellEndpoint.X86_64
