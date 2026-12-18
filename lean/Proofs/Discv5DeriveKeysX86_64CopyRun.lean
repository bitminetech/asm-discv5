import Proofs.Discv5DeriveKeysX86_64CopyEntry
import Proofs.Discv5DeriveKeysBoundary

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open AES128GHASH.RV64 (octets)
open Discv5.Copy.X86_64 (Entry Observation Granted destination source continuation kept readBytes)
open Crypto.X86_64 (byteView_read)
open Crypto.Baseline (Authority)

set_option maxRecDepth 13000
set_option maxHeartbeats 1000000

variable {s u t : Cpu} {layout : LinkLayout} {piece : Piece} {a : Authority}

theorem copy_octets (m : Mem) (p : Address) (n : Nat) :
    octets (byteView m) p n = (readBytes m p n).map UInt8.ofBitVec := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [readBytes, List.map_cons, ← ih]
    rw [octets, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [byteView_read, List.cons.injEq]
    constructor
    · simp
    · unfold octets
      apply List.map_congr_left
      intro i _
      have shift : p + BitVec.ofNat 64 (i + 1) = p + 1 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (1 : Address)]
        rfl
      simp only [Function.comp_apply, byteView_read, shift]

structure CopyRun (piece : Piece) (s u t : Cpu) (a : Authority) (events : List Observation) : Prop where
  entry : Entry (copyGrants a) u
  run : Discv5.Copy.X86_64.Completed u t events
  length : events.length = piece.size + 4
  grants : ∀ e ∈ events, Granted (copyGrants a) u e
  keptRegs : kept t = kept u
  stack : t.regs.get .rsp = frameSP s
  pc : t.rip = resumePC piece s
  cursor : t.regs.get .rax = workspace s + BitVec.ofNat 64 (piece.offset + piece.size)
  payload : piece.Transferred (byteView u.mem) (byteView t.mem) (workspace s) (inputs s)
  live : t.ms = none
  direction : t.flags.df = false

theorem CopySite.invoke (e : CopySite piece s u) (h : Layout s) (g : Grants layout s a)
    (image : CopyImage s a) : ∃ t events, CopyRun piece s u t a events := by
  have entry := e.entry h g image
  have proof := _root_.X86_64.discv5_copy.equal
  obtain ⟨⟨t, events, done, live, steps⟩, _⟩ := proof.termination _ _ entry
  obtain ⟨grants, unchanged⟩ := proof.memorySafety _ _ _ _ entry done
  obtain ⟨data, cursor⟩ := proof.reference _ _ _ _ entry done
  obtain ⟨regs, sp, pc⟩ := proof.abi _ _ _ _ entry done
  have len : u.regs.rdx.toNat = piece.size := e.count
  have dst : u.regs.rdi = workspace s + BitVec.ofNat 64 piece.offset := e.dst
  have src : u.regs.rsi = piece.input (buffers s) (protocol s) := e.src
  refine ⟨t, events, entry, done, ?_, grants, regs, ?_, pc.trans e.link, ?_,
    ⟨?_, ?_⟩, live, done.1.forward entry.dfClear⟩
  · rw [steps, len]
  · change t.regs.rsp = _
    rw [sp, show u.regs.rsp = frameSP s - 8#64 from e.stack]
    bv_omega
  · change t.regs.rax = _
    have amount : u.regs.rdx = BitVec.ofNat 64 piece.size := by rw [← len]; simp
    rw [cursor, dst, amount, BitVec.add_assoc, ← BitVec.ofNat_add]
  · refine Eq.trans ?_ (e.input_bytes h image.label)
    change readBytes t.mem u.regs.rdi u.regs.rdx.toNat =
      readBytes u.mem u.regs.rsi u.regs.rdx.toNat at data
    rw [src, dst, len] at data
    rw [copy_octets, copy_octets, data]
  · intro p away
    have eq := unchanged p (by rw [destination, dst, len]; exact away)
    simp [byteView, Arm64.Memory.ofFn, eq]

end Discv5.DeriveKeys.X86_64
