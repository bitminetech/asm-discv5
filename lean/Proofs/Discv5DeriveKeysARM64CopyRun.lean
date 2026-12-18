import Proofs.Discv5DeriveKeysARM64CopyEntry
import Proofs.Discv5DeriveKeysBoundary

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open AES128GHASH.RV64 (octets)
open Discv5.Copy.ARM64 (Entry Observation Granted destination source continuation kept readBytes size Within wholeCall kept_status writeBytes_perm callTrace_length)
open Crypto.ARM64.Imported (canRead_write8)
open Arm64 (Memory)

set_option maxRecDepth 13000
set_option maxHeartbeats 1000000

variable {s u t : State} {layout : LinkLayout} {piece : Piece}

theorem copy_octets (m : Memory) (p : Address) (n : Nat) :
    octets m p n = (readBytes m p n).map UInt8.ofBitVec := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [readBytes, List.map_cons, ← ih]
    rw [octets, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.cons.injEq]
    constructor
    · simp
    · unfold octets
      apply List.map_congr_left
      intro i _
      have shift : p + BitVec.ofNat 64 (i + 1) = p + 1 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1 : Address)]
        rfl
      simp only [Function.comp_apply, shift]

theorem copy_forward (m : Memory) (p : Address) (bs : List (BitVec 8)) :
    Forward m (m.writeBytes p bs) := by
  refine ⟨fun a => writeBytes_perm m p a bs, ?_⟩
  intro a n read
  induction bs generalizing m p with
  | nil => exact read
  | cons b bs ih => exact ih _ _ (canRead_write8 m p b _ _ read)

structure CopyRun (piece : Piece) (s u t : State) (events : List Observation) : Prop where
  entry : Entry u
  run : Discv5.Copy.ARM64.Completed u t events
  length : events.length = 6 * (piece.size / 8) + 5 * (piece.size % 8) + 4
  grants : ∀ e ∈ events, Granted u e
  keptRegs : kept t = kept u
  stack : t.sp = frameSP s
  pc : t.pc = resumePC piece s
  cursor : t.readReg64 .x0 = workspace s + BitVec.ofNat 64 (piece.offset + piece.size)
  payload : piece.Transferred u.mem t.mem (workspace s) (inputs s)
  progress : Forward u.mem t.mem

theorem CopySite.invoke (e : CopySite piece s u) (h : Layout s) (g : Grants layout s)
    (image : CopyImage s) : ∃ t events, CopyRun piece s u t events := by
  have entry := e.entry h g image
  have proof := _root_.ARM64.discv5_copy.equal
  obtain ⟨t, trace, pc, regs, mem, cursor⟩ := wholeCall entry.cursor rfl
  have done : Discv5.Copy.ARM64.Completed u t _ := ⟨trace, pc, (kept_status regs).trans e.live⟩
  obtain ⟨grants, unchanged, _⟩ := proof.memorySafety _ _ _ entry done
  have data := (proof.reference _ _ _ entry done).2
  have count : size u = piece.size := e.count
  refine ⟨t, _, entry, done, ?_, grants, regs, ?_, pc.trans e.link, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [callTrace_length, count]
  · exact (congrArg (fun v => v.sp) regs).trans e.stack
  · rw [cursor, e.dst, count, BitVec.add_assoc, ← BitVec.ofNat_add]
  · refine Eq.trans ?_ (e.input_bytes h image.label)
    change readBytes t.mem (u.readReg64 .x0) (size u) =
      readBytes u.mem (u.readReg64 .x1) (size u) at data
    rw [e.src, e.dst, count] at data
    rw [copy_octets, copy_octets, data]
  · intro p away
    apply unchanged
    rw [destination, e.dst, count]
    exact fun hit => away (ofWithin _ (h.target piece) hit)
  · rw [mem]; exact copy_forward _ _ _

end Discv5.DeriveKeys.ARM64
