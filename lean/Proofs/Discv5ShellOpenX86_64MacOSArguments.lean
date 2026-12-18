import Proofs.Discv5ShellOpenX86_64MacOSAcquire

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

theorem gate_byte (e : Entry g ep s) (w : Working s t v) (flags : Clobbers) (op : Operation)
    {j : Nat} (fit : j < 152) :
    (gate s t flags op).mem.read (localBase s + BitVec.ofNat 64 j) =
      t.mem.read (localBase s + BitVec.ofNat 64 j) := by
  have inside : (workArea s).Contains (localBase s + BitVec.ofNat 64 j) := by
    simpa using workspace e (off := 0) (width := 152) (by decide) j fit
  rw [gate, (apiFrame e _ flags op).caller e (by simp) (workInFrame inside)]
  change (t.mem.writeSize .q (t.regs.rsp - 8) _).read _ = _
  rw [w.stack]
  apply writeN_outside
  intro k hk eq
  change k < 8 at hk
  have h := congrArg (fun a : Val => a + 8) eq
  dsimp only at h
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 k),← BitVec.add_assoc (localBase s - 8),
    BitVec.sub_add_cancel,show (8 : Val) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add] at h
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp h)
  simp only [BitVec.toNat_ofNat] at same
  omega

theorem gate_word (e : Entry g ep s) (w : Working s t v) (flags : Clobbers) (op : Operation)
    (off : Nat) (fit : off + 4 ≤ 152) :
    ((gate s t flags op).mem.readSize .d (localBase s + BitVec.ofNat 64 off)).truncate 32 =
      (t.mem.readSize .d (localBase s + BitVec.ofNat 64 off)).truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 4 := by omega
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  let ptr := localBase s + BitVec.ofNat 64 off
  change ((gate s t flags op).mem.readN ptr 4).getLsbD i = (t.mem.readN ptr 4).getLsbD i
  have byte : (gate s t flags op).mem.read (ptr + BitVec.ofNat 64 (i/8)) =
      t.mem.read (ptr + BitVec.ofNat 64 (i/8)) := by
    unfold ptr
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact gate_byte e w flags op (by omega)
  open Discv5.Bucket.X86_64 in
    rw [← h,readN_bit _ _ 4 _ _ b (by omega) (by omega),byte,
      readN_bit _ _ 4 _ _ b (by omega) (by omega)]

end Discv5.ShellOpen.X86_64.MacOS
