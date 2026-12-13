import ImportedProofs.Secp256k1Decompress.RISCV64.Publish
import ImportedProofs.Secp256k1Decompress.RISCV64.AffineReturn

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64 (CPU Reg Access Addr Width reg_put reg_advance)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModPow.RISCV64 (run Readable Writable run_allowed_after)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.replay Writable.replay Readable.after Writable.after)
open Secp256k1LiftX (ProjectivePoint)

private theorem append_run (code tail : List Op) (s : CPU) :
    run (code ++ tail) s = run tail (run code s) := by
  simp only [run, List.foldl_append]

private theorem append_data (code tail : List Op) (s : CPU) :
    DataGrants (code ++ tail) s ↔ DataGrants code s ∧ DataGrants tail (run code s) := by
  induction code generalizing s with
  | nil => simp [DataGrants, run]
  | cons head rest ih =>
    change _ ∧ DataGrants (rest ++ tail) (head.step s) ↔
      (_ ∧ DataGrants rest (head.step s)) ∧ DataGrants tail (run rest (head.step s))
    rw [ih, and_assoc]

private theorem advance_write_data (s : CPU) (source : Reg) (dst i : Nat)
    (write : (Access.write (s.reg 18#5 + BitVec.ofNat 64 (dst + i)) .byte).permitted s.mem = true) :
    DataGrants (writeByte source dst i) s := by
  let shift := (s.advance 4).put 31#5 (s.reg source >>> (BitVec.ofNat 6 (8 * (7 - i))).toNat)
  have ptr : shift.reg 18#5 = s.reg 18#5 := by
    unfold shift
    rw [reg_put, if_neg (by decide : (18#5 : Reg) ≠ 0), if_neg (by decide : (18#5 : Reg) ≠ 31#5),
      reg_advance]
  refine ⟨rfl, ?_, trivial⟩
  change ([Access.write (shift.reg 18#5 + BitVec.ofNat 64 (dst + i)) .byte].all
    (Access.permitted shift.mem)) = true
  rw [ptr]
  exact Bool.and_eq_true_iff.mpr ⟨write, rfl⟩

private theorem writes_keep (s : CPU) (source target : Reg) (dst n : Nat) (other : target ≠ 31#5) :
    (run ((List.range n).flatMap (writeByte source dst)) s).reg target = s.reg target := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, append_run]
    exact ((store_byte _ source dst n).2.2 target other).trans ih

private theorem write_grants (s : CPU) (source : Reg) (dst : Nat) (n : Nat)
    (fits : n ≤ 8)
    (writable : ∀ i < n, (Access.write (s.reg 18#5 + BitVec.ofNat 64 (dst + i)) .byte).permitted s.mem = true) :
    DataGrants ((List.range n).flatMap (writeByte source dst)) s := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    let code := (List.range n).flatMap (writeByte source dst)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, append_data]
    refine ⟨ih (by omega) (fun i hi => writable i (by omega)), ?_⟩
    apply advance_write_data
    rw [writes_keep s source 18#5 dst n (by decide)]
    exact run_allowed_after _ _ _ (writable n (by omega))

private theorem load_grants (s : CPU) (off : Nat)
    (read : ∀ i < 4, (Access.read (s.reg 2#5 + BitVec.ofNat 64 (off + 8 * i)) .double).permitted s.mem = true) :
    DataGrants (loadWords off) s := by
  have indices : List.range 4 = [0, 1, 2, 3] := rfl
  have read0 : (Access.read (s.reg 2#5 + BitVec.ofNat 64 off) .double).permitted s.mem = true := by
    simpa only [Nat.mul_zero, Nat.add_zero] using read 0 (by decide)
  have read1 := read 1 (by decide)
  have read2 := read 2 (by decide)
  have read3 := read 3 (by decide)
  simp (config := {decide := true}) [indices, loadWords, scalar, DataGrants, Op.accesses, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, reg_put, reg_advance,
    read0, read1, read2, read3]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem coordinate_grants (s : CPU) (src dst : Nat)
    (read : ∀ i < 4, (Access.read (s.reg 2#5 + BitVec.ofNat 64 (src + 8 * i)) .double).permitted s.mem = true)
    (write : ∀ i < 32, (Access.write (s.reg 18#5 + BitVec.ofNat 64 (dst + i)) .byte).permitted s.mem = true) :
    DataGrants (publishCoordinate src dst) s := by
  let t := run (loadWords src) s
  let a := run (writeWord 17 dst) t
  let b := run (writeWord 16 (dst + 8)) a
  let c := run (writeWord 15 (dst + 16)) b
  have tOutput : t.reg 18#5 = s.reg 18#5 := (load_words_effect s src).output
  have aOutput : a.reg 18#5 = s.reg 18#5 :=
    ((write_word_effect t 17 (by decide) dst).2.2 18 (by decide)).trans tOutput
  have bOutput : b.reg 18#5 = s.reg 18#5 :=
    ((write_word_effect a 16 (by decide) (dst + 8)).2.2 18 (by decide)).trans aOutput
  have cOutput : c.reg 18#5 = s.reg 18#5 :=
    ((write_word_effect b 15 (by decide) (dst + 16)).2.2 18 (by decide)).trans bOutput
  have w0 : DataGrants (writeWord 17 dst) t := by
    apply write_grants t 17 dst 8 (by decide)
    intro j bound
    rw [tOutput]
    exact run_allowed_after _ _ _ (write j (by omega))
  have w1 : DataGrants (writeWord 16 (dst + 8)) a := by
    apply write_grants a 16 (dst + 8) 8 (by decide)
    intro j bound
    rw [aOutput, Nat.add_assoc]
    exact run_allowed_after _ _ _ (run_allowed_after _ _ _ (write (8 + j) (by omega)))
  have w2 : DataGrants (writeWord 15 (dst + 16)) b := by
    apply write_grants b 15 (dst + 16) 8 (by decide)
    intro j bound
    rw [bOutput, Nat.add_assoc]
    exact run_allowed_after _ _ _ (run_allowed_after _ _ _ (run_allowed_after _ _ _ (write (16 + j) (by omega))))
  have w3 : DataGrants (writeWord 14 (dst + 24)) c := by
    apply write_grants c 14 (dst + 24) 8 (by decide)
    intro j bound
    rw [cOutput, Nat.add_assoc]
    exact run_allowed_after _ _ _ (run_allowed_after _ _ _ (run_allowed_after _ _ _
      (run_allowed_after _ _ _ (write (24 + j) (by omega)))))
  unfold publishCoordinate
  simp only [append_data, append_run]
  exact ⟨⟨⟨⟨load_grants s src read, w0⟩, w1⟩, w2⟩, w3⟩

theorem Entry.publication_data {s t : CPU} {steps : List (List Access)} {point : ProjectivePoint}
    (h : Entry s) (path : Replay (images s.pc) s steps t) (result : AffineReturned s t point) :
    DataGrants publish t := by
  have stackRead := Readable.replay h.stackRead path
  have outputWrite := Writable.replay h.outputWrite path
  let x := run (publishCoordinate 96 0) t
  have low := publish_coordinate t 96 0
  have reads (q : CPU) (read : Readable q.mem (stack s))
      (sp : q.reg 2#5 = s.reg 2#5 - 272#64) (off : Nat) (align : off % 8 = 0) (fit : off + 8 ≤ 272) :
      (Access.read (q.reg 2#5 + BitVec.ofNat 64 off) .double).permitted q.mem = true := by
    have address : q.reg 2#5 + BitVec.ofNat 64 off = (stack s).base + BitVec.ofNat 64 (512 + off) := by
      change _ = s.reg 2#5 - 784#64 + _
      rw [sp, BitVec.ofNat_add]
      bv_omega
    rw [address]
    exact read.window _ (by omega) (by change _ ≤ 784; omega)
  have writes (q : CPU) (write : Writable q.mem (destination s))
      (dest : q.reg 18#5 = s.reg 11#5) (off : Nat) (fit : off < 64) :
      (Access.write (q.reg 18#5 + BitVec.ofNat 64 off) .byte).permitted q.mem = true := by
    rw [dest]
    have address := Crypto.ARM64.Imported.caller_region_contains_offset (destination s) write.extent off fit
    have permission := write.bytes _ address
    simpa [Access.permitted, Width.bytes, Nat.mod_one, destination] using permission
  have first := coordinate_grants t 96 0
    (fun i bound => reads t stackRead result.sp (96 + 8 * i) (by omega) (by omega))
    (fun i bound => by simpa only [Nat.zero_add] using writes t outputWrite result.output i (by omega))
  have second := coordinate_grants x 128 32
    (fun i bound => reads x (Readable.after stackRead _) (low.stack.trans result.sp)
      (128 + 8 * i) (by omega) (by omega))
    (fun i bound => writes x (Writable.after outputWrite _) (low.output.trans result.output) (32 + i) (by omega))
  unfold publish
  simp only [append_data, append_run]
  exact ⟨⟨first, second⟩, by constructor <;> trivial⟩

end Discv5.Imported.Secp256k1Decompress.RISCV64
