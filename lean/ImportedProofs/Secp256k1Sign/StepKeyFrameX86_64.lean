import ImportedProofs.Secp256k1Sign.StepOwnedX86_64
import ImportedProofs.Secp256k1Sign.StepRetainX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open RecordBuild.Change (window)
open OwnedKey.X86_64 (Entry Completed Access Authority stack)
open Discv5.Bucket.X86_64 (writeN_outside)

theorem same_word (s u : Mem) (a : Word)
    (eq : ∀ i < 8, u.read (a+BitVec.ofNat 64 i) = s.read (a+BitVec.ofNat 64 i)) :
    u.readSize .q a = s.readSize .q a := by
  have bytes (i : Nat) (hi : i < 8) :
      Action.littleByte (u.readSize .q a) i = Action.littleByte (s.readSize .q a) i := by
    have left := qword_view u a 8 0 (by decide) (by decide) i hi
    have right := qword_view s a 8 0 (by decide) (by decide) i hi
    have zero : a + BitVec.ofNat 64 0 = a := by bv_omega
    rw [zero] at left right
    exact left.symm.trans ((eq i hi).trans right)
  apply BitVec.eq_of_getLsbD_eq
  intro bit bound
  have same := congrArg (fun x : BitVec 8 => x.getLsbD (bit%8)) (bytes (bit/8) (by omega))
  simp only [Action.littleByte,BitVec.getLsbD_extractLsb',Nat.mod_lt bit (by decide : 0 < 8),
    decide_true,Bool.true_and,Nat.div_add_mod] at same
  exact same

def outsideKey (l : LinkLayout) (base : Word) (s : Cpu) (a : Word) :=
  ¬(stack (enter l .ownedKey base s)).Contains a ∧
    ∀ j < 8, a ≠ s.regs.rsp - 8 + BitVec.ofNat 64 j

theorem key_frame (l : LinkLayout) (base : Word) (s u : Cpu) (n : Nat)
    {auth : Authority} (entry : Entry auth (enter l .ownedKey base s)) {trace : List Access}
    (done : Completed (enter l .ownedKey base s) u trace)
    (region : ∀ i < n, outsideKey l base s (position s + BitVec.ofNat 64 i))
    (locals : ∀ i < 16, outsideKey l base s (s.regs.rsp + BitVec.ofNat 64 i)) :
    Retained s u n := by
  have equal := _root_.X86_64.discv5_owned_key.equal
  obtain ⟨_,sp,_,_,_,_,_,cursor,_⟩ := equal.abi _ _ _ _ entry done
  have outside := (equal.memorySafety _ _ _ _ entry done).2
  have unchanged (a : Word) (h : outsideKey l base s a) : u.mem.read a = s.mem.read a := by
    rw [outside a h.1]
    exact writeN_outside s.mem _ _ (base+411) 8 h.2
  have restored : u.regs.rsp = s.regs.rsp := by
    change u.regs.rsp = s.regs.rsp - 8 + 8 at sp
    rw [sp]
    bv_omega
  refine ⟨cursor,?_,?_,fun i hi => unchanged _ (region i hi)⟩
  · rw [limit,limit,restored]
    exact same_word _ _ _ (fun i hi => unchanged _ (locals i (by omega)))
  · rw [eventCount,eventCount,restored]
    apply same_word
    intro i hi
    apply unchanged
    have h := locals (8 + i) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    exact h

end Discv5.Step.X86_64
